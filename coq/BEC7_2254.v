(* BEC7_2254.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2254) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2254_00 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA0RG_1RD1RF_0RD---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA0LG_1LD1LF_0LD---_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2254_01 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1LA1LA_1RG1RF_0RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1RA1RA_1LG1LF_0LG---_1RA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2254_02 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_1RC1LA_1RG1RF_0RG---_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LE1RD_1LC1RA_1LG1LF_0LG---_1RA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2254_03 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RG1LD_1LA0RB_1RD1RF_0RD---_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LG1RD_1RA0LB_1LD1LF_0LD---_0RG1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2254_04 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RG1LD_1LA0RB_1RG1RF_0RD---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LG1RD_1RA0LB_1LG1LF_0LD---_1LD1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_07 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LD0RC_1RE1LD_1RF1LA_0RB0RC_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_08 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LD0RC_1RE1LD_1RF1LA_0RB0RF_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_09 : ~halts (TM_from_str "1RB0LA_0LC0RG_0LF1RD_1RE1LA_0RB0RE_1RD1LF_---1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_10 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RD0RB_0RE0LF_1LF1RF_1LA1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1LD0LB_0LE0RF_1RF1LF_1RA1LC_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_11 : ~halts (TM_from_str "1RB0LA_0LC1LA_0LG1RD_1RE---_0RF0RE_0LC0RC_1RB1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_12 : ~halts (TM_from_str "1RB0LA_0LC1LD_1LG0LD_1LE0RF_0RD0LC_1RC1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RD_1RG0RD_1RE0LF_0LD0RC_1LC1LF_---1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_13 : ~halts (TM_from_str "1RB0LA_0LC1RB_0RD1RC_1LE1RE_1LA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_0LD1LC_1RE1LE_1RA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_14 : ~halts (TM_from_str "1RB0LA_0LC1RB_0RD1RC_1LE1RF_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_0LD1LC_1RE1LF_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_15 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LA1RD_0RE0RA_1LC1RF_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RA1LD_0LE0LA_1RC1LF_---1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_16 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LA1RD_0RE0RA_1LC1RF_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RA1LD_0LE0LA_1RC1LF_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_17 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LA1RD_0RE1RF_1LC1RD_1RG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RA1LD_0LE1LF_1RC1LD_1LG0LF_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_18 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC0RE_1LA0LF_1RG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC0LE_1RA0RF_1LG0LA_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_19 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC0RE_1LA1LF_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC0LE_1RA1RF_1LF0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_20 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LA---_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RA---_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_21 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LA---_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RA---_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_22 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LA0RG_0LF0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RA0LG_0RF0LE_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_23 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LA0RG_1LB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RA0LG_1RB0LE_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2254_24 : ~halts (TM_from_str "1RB0LA_0LC1RB_1LE1RD_0RC1RF_1LA1LB_1LE0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1RE1LD_0LC1LF_1RA1RB_1RE0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
