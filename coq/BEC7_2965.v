(* BEC7_2965.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2965) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RB_0LE1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LB_0RE1LG_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RB_0LE1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LB_0RE1LG_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RB_0LE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LB_0RE1LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RC_0LE0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LC_0RE0LG_0RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RC_0LE1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LC_0RE1LG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RC_0LE1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LC_0RE1LG_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RB0LD_0RE0LC_1RA0RC_0LE1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LB0RD_0LE0RC_1LA0LC_0RE1LG_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RF1RD_1RF1LE_1LB0LE_0LG0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LF1LD_1LF1RE_1RB0RE_0RG0LA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_08 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RB_1RB0LD_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LB_1LB0RD_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_09 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RB_1RB0LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LB_1LB0RD_0RE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_10 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RB_1RB0LD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LB_1LB0RD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_11 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RB_1RB0LD_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LB_1LB0RD_0RE1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RC_1RB0LD_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LC_1LB0RD_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_13 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RC_1RB0LD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LC_1LB0RD_0RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_14 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RC_1RB0LD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LC_1LB0RD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_15 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_0RE0LF_1RA0RC_1RB0LD_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_---0RD_0LE0RF_1LA0LC_1LB0RD_0RE1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2965_16 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0LE0LC_1RA0RC_1RE---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0RE0RC_1LA0LC_1LE---_0RE0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_17 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RB_0LA---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LB_0RA---_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_18 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RB_0LA---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LB_0RA---_0RE0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_19 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RB_0LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LB_0RA---_0RE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_20 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RB_0LA---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LB_0RA---_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_21 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RC_0LA---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LC_0RA---_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_22 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RC_0LA---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LC_0RA---_0RE0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2965_23 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RF0LD_0RE0LC_1RA0RC_0LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_0LF0RD_0LE0RC_1LA0LC_0RA---_0RE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2965_24 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1RD_1RF0LE_0RA1LC_1RE0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1LD_1LF0RE_0LA1RC_1LE0LA_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
