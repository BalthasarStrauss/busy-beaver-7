(* BEC7_2230.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2230) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2230_01 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RA_0LE0LD_1LB1RF_1RG1LD_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LA_0RE0RD_1RB1LF_1LG1RD_0LB1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G D [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=000001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2230_10 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RB_1RC1LE_1LD0LF_1LA0LE_1RC1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E G [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2230_21 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RB_0LD1LE_1LF1LC_0LA1RB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LB_0RD1RE_1RF1RC_0RA1LB_1RC0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2230_22 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RC_1LE1RE_0LF0LD_0RG1LD_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD0LC_1RE1LE_0RF0RD_0LG1RD_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [1] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
