(* BEC7_2544.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2544) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_00 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RE_1LF0LE_0RF1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LE_1RF0RE_0LF1LB_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_01 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RE_1RB0LF_1RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LE_1LB0RF_1LB0RE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_02 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RE_1RB0LF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LE_1LB0RF_1LB0RF_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_03 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RE_1RF0LE_0LF1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LE_1LF0RE_0RF1LB_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_04 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RE_1RF0LE_0RC0LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LE_1LF0RE_0LC0RG_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_05 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RE_1RF0LE_0RC1RB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LE_1LF0RE_0LC1LB_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_06 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RF_---0LF_0LG0LF_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LF_---0RF_0RG0RF_0LA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_07 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RF_---0LF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LF_---0RF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_08 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RF_1RB0LF_1RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LF_1LB0RF_1LB0RE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_09 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RF_1RC0LE_1RB0LA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LF_1LC0RE_1LB0RA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_10 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RF_1RC0LE_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LF_1LC0RE_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_11 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RG_---0LF_1RB0LF_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LG_---0RF_1LB0RF_1LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_12 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RG_0RF0LE_0LA---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LG_0LF0RE_0RA---_1LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_13 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RG_0RF0LE_0LG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LG_0LF0RE_0RG---_1LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_14 : ~halts (TM_from_str "1RB0RD_0RC0LG_1LD1RG_1LE0RG_1RF0LE_0RC---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RG_1RD1LG_1RE0LG_1LF0RE_0LC---_1LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2544_15 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD---_1LE0LE_1LA1LE_0RG1LA_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD---_1RE0RE_1RA1RE_0LG1RA_0RB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2544_16 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD---_1LE0LE_1LA1LE_0RG1LA_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD---_1RE0RE_1RA1RE_0LG1RA_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [0] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [1] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2544_17 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD0RD_1LE1RG_0RB1LD_---0LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD0LD_1RE1LG_0LB1RD_---0RG_1LA0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2544_18 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD---_1LE0LE_1LA0RF_1RA0LB_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD---_1RE0RE_1RA0LF_1LA0RB_1LD1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2544_19 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD---_1LE0LE_1LA0RF_1RA1LD_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD---_1RE0RE_1RA0LF_1LA1RD_1LD1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2544_20 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_---1RA_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_---1LA_0RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2544_21 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_---1RA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_---1LA_0RA1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2544_22 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1RF_1LE0RE_1RB0LE_---1RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1LF_1RE0LE_1LB0RE_---1LA_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2544_23 : ~halts (TM_from_str "1RB0RD_0RC1LA_1LD0LE_0LE1RB_1RA1LF_1LC0LG_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [1] [0;1;1;0] [0;0;1;0] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] [0;0;1] [1] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0010 *)
