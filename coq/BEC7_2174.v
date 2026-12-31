(* BEC7_2174.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2174) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2174_01 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD0RD_1LE1LG_1LA0RB_1RE1LE_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A F [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2174_02 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LA1RD_0RE1LB_1LF0RG_1LA0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LF_1RA1LD_0LE1RB_1RF0LG_1RA0LC_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_03 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA0RG_1RB1RF_1LB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA0LG_1LB1LF_1RB0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_04 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_1LA1RE_1RB1RF_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1LE_1RA1LE_1LB1LF_0RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_05 : ~halts (TM_from_str "1RB0LA_0RC0LD_0LD1RD_0RE1RF_1LE0LA_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_0RD1LD_0LE1LF_1RE0RA_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_06 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD0RE_1LA1RA_1RB0RF_0LB1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD0LE_1RA1LA_1LB0LF_0RB1LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_07 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RD_1LA1RE_0LF0RG_1RB1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LD_1RA1LE_0RF0LG_1LB1LF_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_08 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RD_1LA1RE_1RB0RF_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LD_1RA1LE_1LB0LF_0LG0RC_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_09 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RE_1RB1RF_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LE_1LB1LF_0RD0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_10 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD0RD_1LA1LE_1RE1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD0LD_1RA1RE_1LE1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_11 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0LE_0RG1RF_1RB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0RE_0LG1LF_1LB0LD_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_12 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RE_0RA1RF_1RB1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LE_0LA1LF_1LB1LG_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_13 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA1RA_0LD1RF_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA1LA_0RD1LF_0RC0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_14 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RB_0RC0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LB_0LC0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_15 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RE_0RC0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LE_0LC0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_16 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RF_1LE0RE_1RB0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RF_1RD1LF_1RE0LE_1LB0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2174_17 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_---1RE_0RG1RF_1LG0LG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_---1LE_0LG1LF_1RG0RG_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2174_18 : ~halts (TM_from_str "1RB0LA_0RC0RF_0RD0RC_1LD0LE_1LF1LE_1RG1RD_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2174_19 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RD_1LA1RE_1RF0LD_1RB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LD_1RA1LE_1LF0RD_1LB0LG_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2174_20 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RE_1LA---_0RA1RF_1RG0LB_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LE_1RA---_0LA1LF_1LG0RB_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2174_21 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RE_1LA---_0RG1RF_1LB1RG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LE_1RA---_0LG1LF_1RB1LG_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2174_22 : ~halts (TM_from_str "1RB0LA_0RC1LC_1RD0LA_1LE1RF_0LC1LA_1RG0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RC_1LD0RA_1RE1LF_0RC1RA_1LG0LF_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2174_23 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA1RG_---1RF_1RB0RF_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA1LG_---1LF_1LB0LF_1RD1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2174_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LC1RD_0RE1RF_1LE0LA_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RC1LD_0LE1LF_1RE0RA_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
