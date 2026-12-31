(* BEC7_2160.v — 14 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2160) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2160_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE0LD_1RE1LF_1RA0LB_0LG---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_0RE0RD_1LE1RF_1LA0RB_0RG---_1RC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2160_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_---0LD_0LE0LG_1LF1LE_1RA1RF_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_---0RD_0RE0RG_1RF1RE_1LA1LF_0RC1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)
