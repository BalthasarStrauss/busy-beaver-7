(* BEC7_2264.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2264) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2264_00 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1LD1RF_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1RD1LF_1LB0LG_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2264_01 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1RF0LB_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1LF0RB_1LB0LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2264_02 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1RF0LB_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1LF0RB_1LB0LG_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2264_03 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1RF0LD_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1LF0RD_1LB0LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2264_04 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RE_1LA---_0RG1RF_1RG0LB_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LE_1RA---_0LG1LF_1LG0RB_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2264_05 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RE_1LA0LF_---1RD_0RF1RG_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LE_1RA0RF_---1LD_0LF1LG_0LD1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_06 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RD_1LA1RE_1RF0RG_1LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LD_1RA1LE_1LF0LG_1RG1LF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_07 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RD_1LA1RE_1RB0RF_---0RA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LD_1RA1LE_1LB0LF_---0LA_0LC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_08 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RD_1LA1RE_1RB0RF_---0RA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LD_1RA1LE_1LB0LF_---0LA_1RF1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_09 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_0LF0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_0RF0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_10 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1LB0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1RB0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_11 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1LG0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1RG0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_12 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1RB0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1LB0LD_0LC1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_13 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1RB0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1LB0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_14 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1RG0RD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1LG0LD_1RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2264_15 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA1RG_---1RF_1RB0RF_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA1LG_---1LF_1LB0LF_1LD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LC1RD_0RE1RE_1LF0RG_1LA1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RC1LD_0LE1LE_1RF0LG_1RA1RB_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LC1RD_0RE1RE_1LF0RG_1LA1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RC1LD_0LE1LE_1RF0LG_1RA1LB_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LC1RD_0RE1RG_1LF---_1LA0RA_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RC1LD_0LE1LG_1RF---_1RA0LA_0RG0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LC1RD_0RE1RG_1LF---_1LA0RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RC1LD_0LE1LG_1RF---_1RA0LA_1RB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LC1RD_0RE1RG_1LF---_1LA0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RC1LD_0LE1LG_1RF---_1RA0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LC1RD_1RE1RF_1LE1LA_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RC1LD_1LE1LF_1RE1RA_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_0RE1RF_1LE0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_0LE1LF_1RE0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RE_1LE0RG_1LA1RF_1LB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LE_1RE0LG_1RA1LF_1RB0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2264_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RE_1LE0RG_1LA1RF_1RB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LE_1RE0LG_1RA1LF_1LB0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
