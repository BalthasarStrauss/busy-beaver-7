(* BEC7_2251.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2251) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2251_00 : ~halts (TM_from_str "1RB---_1RC1RE_0RD0LG_1LA0RD_0LF0RD_0LC1LF_1LD1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2251_01 : ~halts (TM_from_str "1RB---_1RC1RE_1LC0LD_0LF1LA_0RB0RE_1RB1LG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RC0RD_0RF1RA_0LB0LE_1LB1RG_1RF0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2251_02 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RC_1LE0LC_1LF0RF_1LA0LG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LC_1RE0RC_1RF0LF_1RA0RG_0LA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2251_03 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RE_1LB1LE_0LG0LF_0LB0RA_1LA1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E E [1] [1] [1;1;0] [1;0;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2251_06 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LE0LA_1LB0LG_1LD0LF_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1RE0RA_1RB0RG_1RD0RF_1RD0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2251_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RE_1LF1LC_1RC0LD_0RB1RG_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LE_1RF1RC_1LC0RD_0LB1LG_1LA0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2251_17 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RB_1LE1LE_1LF0LE_0LA1LD_1RC1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E G [1] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2251_18 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1LC_0RF0LE_1LF0LE_1LA0RF_0LC0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2251_19 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RC_1LE0RC_0LF0LE_0RA1RD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LC_1RE0LC_0RF0RE_0LA1LD_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
