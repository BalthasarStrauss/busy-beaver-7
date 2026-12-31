(* BEC7_2164.v — 23 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2164) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=11110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=100 *)
Lemma bec7_2164_04 : ~halts (TM_from_str "1RB0LA_0RC1LA_1LD0RE_0LD1LE_0RB1LF_1RG0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RA_1RD0LE_0RD1RE_0LB1RF_1LG0LF_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [0] [0] [0;0;0] [1;0;0] [0;0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10000 *)
Lemma bec7_2164_18 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD1RE_1LB0LD_1RF0RC_1RG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD1LE_1RB0RD_1LF0LC_1LG---_0RA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0;0;0;0] [1;0;0;0;0] [1;1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)
