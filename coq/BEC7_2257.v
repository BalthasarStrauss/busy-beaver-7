(* BEC7_2257.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2257) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_00 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RA_0LD1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LA_0RD1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_01 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RA_0LE1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LA_0RE1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_02 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RA_1RB1RF_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LA_1LB1LF_0RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_03 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RB_1RB1RF_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LB_1LB1LF_1RD0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_04 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RB_1RB1RF_1LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LB_1LB1LF_1RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_05 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RB_1RD1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LB_1LD1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_06 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RB_1RD1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LB_1LD1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_07 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RE_1RB1RF_1RG0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LE_1LB1LF_1LG0LF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_08 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LD0LA_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RD0RA_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_09 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LD0LA_1RB1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RD0RA_1LB1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_10 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RA_---0LA_0LF1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LF_1RE0LA_---0RA_0RF1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_11 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RA_---0LA_1RB1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LF_1RE0LA_---0RA_1LB1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_12 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RF_---0LA_1RB1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LF_1RE0LF_---0RA_1LB1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_13 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RF_1LE0RF_---0LA_1RB1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LF_1RE0LF_---0RA_1LB1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_14 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LC1RD_0RE1RF_1LE0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RC1LD_0LE1LF_1RE0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_15 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LC1RD_0RE1RG_1LF---_1LA0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RC1LD_0LE1LG_1RF---_1RA0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_16 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LC1RD_1RE1RF_1LE1LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RC1LD_1LE1LF_1RE1RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_17 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LD1RD_0RE1RG_1LF---_1LA0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RD1LD_0LE1LG_1RF---_1RA0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_18 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LD1RD_1RE1RF_1LE1LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RD1LD_1LE1LF_1RE1RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_19 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LD1RD_1RE1RG_1LF0RA_---1LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RD1LD_1LE1LG_1RF0LA_---1RA_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_20 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0LC_1LA1RE_1RB0RF_1RD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD0RC_1RA1LE_1LB0LF_1LD0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_21 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0LC_1LA1RE_1RB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD0RC_1RA1LE_1LB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_22 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0LE_1LA1RG_0RF0RA_1RD---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD0RE_1RA1LG_0LF0LA_1LD---_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_23 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0RE_1LA1RG_---1LF_1RD0RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD0LE_1RA1LG_---1RF_1LD0LA_1LB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2257_24 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1LE_1LA1RF_0RD---_1RB1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1RE_1RA1LF_0LD---_1LB1LG_1LE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
