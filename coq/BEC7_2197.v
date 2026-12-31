(* BEC7_2197.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2197) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=0101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2197_08 : ~halts (TM_from_str "1RB1LA_0LC0LG_1RE1RD_0LE---_1RF0RE_1LB1RC_1LB0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2197_09 : ~halts (TM_from_str "1RB1LA_0LC1LD_---0LD_1LE0RD_1RF1LB_0RA0LG_1RE0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2197_10 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LD0LB_1RE0RE_0LF0RD_0LA1LG_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0101 *)
Lemma bec7_2197_11 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LD0RG_0LE1LC_0RA1LC_---1LG_0LA1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
