// A 4-bit counter with synchronous reset and enable, and an output selector.
// Synthesised with Yosys into counter4_yosys.json (see logic_schematic_counter4.py).
module counter4(input clk, input rst, input en, input [1:0] sel, output reg [3:0] q,
                output y);
  always @(posedge clk)
    if (rst) q <= 4'd0;
    else if (en) q <= q + 4'd1;
  assign y = sel[1] ? q[3] : (sel[0] ? 1'b1 : q[0]);
endmodule
