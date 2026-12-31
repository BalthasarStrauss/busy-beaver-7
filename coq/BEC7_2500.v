(* BEC7_2500.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2500) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2500_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LF_1RF1LC_0LC1LG_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2500_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0RD_0LE1LD_1RA1LC_0LD0RG_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2500_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LC---_1LF0LB_1LG1LA_0RF0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2500_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LC---_1LF0LB_1LG1LA_1RA0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2500_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LC---_1LF0LB_1LG1LA_1RB0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2500_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LF1LD_1LE0RG_0LF---_1RA0LG_0LF1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2500_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LF1LD_1LE1LF_0LF---_1RA0LG_0LF1LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2500_08 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LF1LD_1LE1LF_0LF0RG_1RA0LE_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2500_09 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG0LD_1LE1LC_1RA1LD_0LE1RA_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2500_10 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG1LD_1LE1LF_0LF1LC_1RA0LE_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2500_11 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LG1LD_1LE1LF_0LF1LC_1RA0LE_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2500_12 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RC1LD_1LE1LF_0LF---_1RA0LG_0LF1LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2500_13 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RC1LD_1LE1LF_0LF0RG_1RA0LE_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2500_14 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD0LB_0LG0RE_1RA1LF_1LD---_1RE0LD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2500_15 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD0LC_1RE1LE_1RD0RF_1RA1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0RD0RC_1LE1RE_1LD0LF_1LA1LB_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2500_16 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE0LD_0LC1RF_1LB0RD_1RE---_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_0LE0RD_0RC1LF_1RB0LD_1LE---_0RA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2500_18 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_0RD0LE_1RF1LD_1RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_0LD0RE_1LF1RD_1LE0LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2500_19 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LE0LD_0LE1LF_1RA1LB_1RD0LF_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2500_21 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_0LA0LE_0LF1LE_1RG1LF_0LG0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2500_22 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_0LA0LE_0LF1LE_1RG1LF_1RC0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2500_23 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RA_0LF0LE_0LF1LE_1RG1LF_1RC0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2500_24 : ~halts (TM_from_str "1RB0RA_1RC---_0LD0RG_0LE0LE_0LF1LD_1LG0RD_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
