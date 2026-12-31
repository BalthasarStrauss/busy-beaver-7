(* BEC7_2202.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2202) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2202_00 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RC_0LA0RE_1LG1LA_0LE1LD_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_01 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_---1LE_0LF---_1LG0LB_1LB1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_02 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LF1LE_0LB---_1RG0LB_1LB1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_03 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0LF1LE_0LB0LG_1RG---_1LB1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_04 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_0RB1LE_0LF---_0LD0LA_1LB1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_05 : ~halts (TM_from_str "1RB1LD_1RC1LG_0LA0RC_1LF1LE_0LB0LB_0RG---_1LB1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2202_07 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RE_1RC0LD_0RG1RF_1LB1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LE_1LC0RD_0LG1LF_1RB1LC_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2202_08 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA1LG_0RB0LE_1RF0LE_1LA---_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA1RG_0LB0RE_1LF0RE_1RA---_1LE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2202_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RC_---1LC_1RF1LF_0LG1LG_1RB0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD1RB_1LA0LD_0RF0RA_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LE_1RD1LB_1RA0RD_0LF0LA_1RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=00101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2202_17 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LE_1RB0LD_1RB0RF_0RA---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RE_1LB0RD_1LB0LF_0LA---_1RB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2202_18 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LE_1RB0LD_1RB0RF_0RA---_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RE_1LB0RD_1LB0LF_0LA---_1LE0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_19 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1LA0LE_1LF0LA_1RB0RB_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A G [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2202_21 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD1LC_1RA0LA_1LA1RD_1RG0RB_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2202_22 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD1LC_1RA0LA_1LA1RD_1RG0RB_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2202_23 : ~halts (TM_from_str "1RB1LE_0LC1RA_0LD1LC_1LA0LF_1LA0RB_---1LG_1LD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
