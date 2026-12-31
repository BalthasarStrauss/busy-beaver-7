(* BEC7_2252.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2252) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2252_00 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1LF_0RE0RE_1LF0LE_0LG0RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD1RF_0LE0LE_1RF0RE_0RG0LF_0LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;1;0;0] [0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2252_01 : ~halts (TM_from_str "1RB0LA_0LB1LC_0RD0LA_1LB1RE_1RF0RG_1RD1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_0LD0RA_1RB1LE_1LF0LG_1LD1LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2252_02 : ~halts (TM_from_str "1RB0LA_0LB1LC_1LA0RD_0LE0RE_1RG1RF_0RC---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1RA0LD_0RE0LE_1LG1LF_0LC---_1LC1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_03 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD0LE_1LE1RE_1LA1RF_1RC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD0RE_1RE1LE_1RA1LF_1LC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_04 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD0LF_1LE1RF_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD0RF_1RE1LF_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_05 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD0LF_1LE1RF_1LA0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD0RF_1RE1LF_1RA0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_06 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD0LG_1LE1RF_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD0RG_1RE1LF_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_07 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD0LG_1LE1RF_1LA0RA_---1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD0RG_1RE1LF_1RA0LA_---1LG_1RB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_08 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD0LG_1LE1RF_1LA0RA_---1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD0RG_1RE1LF_1RA0LA_---1LG_1LC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_09 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RB_1LE1RE_1LA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LB_1RE1LE_1RA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_10 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RB_1LE1RF_1LA0RA_---1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LB_1RE1LF_1RA0LA_---1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2252_11 : ~halts (TM_from_str "1RB0LA_0LB1RC_1LD1RG_0RE1LC_1LF0RE_1LA---_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_1RD1LG_0LE1RC_1RF0LE_1RA---_1LA1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A A [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_12 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1RC_1LE1RE_1LA1RF_1RC0RG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1LC_1RE1LE_1RA1LF_1LC0LG_0LF0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_13 : ~halts (TM_from_str "1RB0LA_0LC0LA_0RD0LD_0RE1LG_0RF1RE_1LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RA_0LD0RD_0LE1RG_0LF1LE_1RG0RD_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_14 : ~halts (TM_from_str "1RB0LA_0LC0LA_0RD0LD_0RE1LG_0RF1RE_1LG0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RA_0LD0RD_0LE1RG_0LF1LE_1RG0LF_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_15 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LE1RD_0RC1RF_1LA---_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1RE1LD_0LC1LF_1RA---_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_16 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LE1RD_0RC1RF_1LA0RG_1RB0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1RE1LD_0LC1LF_1RA0LG_1LB0LE_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_17 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LE1RD_0RC1RF_1LA1RA_0LE0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1RE1LD_0LC1LF_1RA1LA_0RE0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_18 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LE1RD_0RC1RF_1LE0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1RE1LD_0LC1LF_1RE0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_19 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LE1RD_0RC1RG_1LF0RA_---0LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1RE1LD_0LC1LG_1RF0LA_---0RA_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_20 : ~halts (TM_from_str "1RB0LA_0LC0LE_1LE1RD_0RC1RF_1LA1RA_0LE0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RE_1RE1LD_0LC1LF_1RA1LA_0RE0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_21 : ~halts (TM_from_str "1RB0LA_0LC0LE_1LE1RD_0RC1RF_1LA1RA_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RE_1RE1LD_0LC1LF_1RA1LA_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_22 : ~halts (TM_from_str "1RB0LA_0LC0LE_1LE1RD_0RC1RF_1LA1RA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RE_1RE1LD_0LC1LF_1RA1LA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2252_23 : ~halts (TM_from_str "1RB0LA_0LC0LE_1LE1RD_0RC1RF_1LA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RE_1RE1LD_0LC1LF_1RA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)
