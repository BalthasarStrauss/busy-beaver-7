(* BEC7_2267.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2267) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0LE0RA_---1RF_1LA1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0RE0LA_---1LF_1RA1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0LE0RA_1LA1RE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0RE0LA_1RA1LE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RA_---0LA_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LA_---0RA_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RA_---0LA_1LB1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LA_---0RA_1RB1LG_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RA_---0LA_1RG0LC_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LA_---0RA_1LG0RC_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RA_---0LA_1RG0LC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LA_---0RA_1LG0RC_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RE_0RC0LA_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LE_0LC0RA_---1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RF_---0LA_1RB1RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LF_---0RA_1LB1LG_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RF_---0LA_1RB1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LF_---0RA_1LB1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_1LE0RG_---0LA_0RD1RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_1RE0LG_---0RA_0LD1LG_1LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RG_1LE0RA_1LA1RF_---1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LG_1RE0LA_1RA1LF_---1RA_0RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RG_1LE0RB_1LA1RF_---1LA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LG_1RE0LB_1RA1LF_---1RA_1RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2267_12 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0LE_1LA1LC_0RA1RF_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0RE_1RA1RC_0LA1LF_1LG---_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2267_13 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0LE_1LA1LC_0RF1RG_1RB0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0RE_1RA1RC_0LF1LG_1LB0LE_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2267_14 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0LE_1LA1RC_0RF1RG_1RB0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0RE_1RA1LC_0LF1LG_1LB0LE_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2267_15 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1LA0RG_1RB1RF_1LB1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1RA0LG_1LB1LF_1RB1LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2267_17 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0LE_0RF1RG_1RG0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA0RE_0LF1LG_1LG0LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_18 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RF_0RE1RD_1LF---_1LA1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LF_0LE1LD_1RF---_1RA1LG_1LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_19 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_0LC1RB_1LA1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_0RC1LB_1RA1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2267_20 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_0RA1RF_1RA1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_0LA1LF_1LA1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2267_21 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_1RF0LC_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_1LF0RC_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2267_22 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RA_---1RF_1LB1RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LA_---1LF_1RB1LG_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2267_23 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RA_0RA1RF_1LB1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LA_0LA1LF_1RB1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B A [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2267_24 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RE_0LF0RE_1RG1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LE_0RF0LE_1LG1LF_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.
