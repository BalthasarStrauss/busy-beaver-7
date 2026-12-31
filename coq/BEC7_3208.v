(* BEC7_3208.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3208) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3208_00 : ~halts (TM_from_str "1RB1RG_0RC1RE_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3208_01 : ~halts (TM_from_str "1RB1RG_0RC1RE_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=1100 *)
Lemma bec7_3208_02 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0RA_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [0] [0] [0;1;0;0] [1;1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_3208_03 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1RD_0RE1RD_1LC0RG_1RF0LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0RF1LD_0LE1LD_1RC0LG_1LF0RC_1RF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_3208_04 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1RC_1LE0RG_0LF1RC_1RF0LE_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0LD1LC_1RE0LG_0RF1LC_1LF0RE_1RF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3208_05 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_1LE0LB_1RF1LC_0RD0RA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE0LD_1RE0RB_1LF1RC_0LD0LA_1LF0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3208_06 : ~halts (TM_from_str "1RB1RG_1LC---_1LE1RD_0RA0LE_1RF1LC_1RD0LC_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE1LD_0LA0RE_1LF1RC_1LD0RC_1LF0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3208_07 : ~halts (TM_from_str "1RB1RG_1LC---_1LE1RD_0RA0LE_1RF1LC_1RD0RA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE1LD_0LA0RE_1LF1RC_1LD0LA_1LF0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3208_08 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1RD_0RE0LC_1RF0RA_1LD0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1LD_0LE0RC_1LF0LA_1RD0LB_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [1;0] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0] [1;1] [0;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_3208_09 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RE1LA_1RA0RC_1RD1RF_0RE---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_1LE1RA_1LA0LC_1LD1LF_0LE---_1RC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0;1;0] [0;0;0;1] [0;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [0;1;1;1] [0;0;0;1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_3208_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0RD_1LF1LE_1LD---_0RA0LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RD0LD_1RF1RE_1RD---_0LA0RC_1LA0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [1;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0] [1;1;1] [0;0;1] [1;1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_3208_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF1RD_0LE1RE_1RF0RB_1LD0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF1LD_0RE1LE_1LF0LB_1RD0RF_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F F [1] [0] [1;1;0;0;0] [0;1;0;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0;0] [0;1;0;0;0] [1;1;0;0;1] [0;1] [1] [0] F F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_3208_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_1LF---_0RA1LF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_1RF---_0LA1RF_1LF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_3208_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_1LF---_0RA1LG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_1RF---_0LA1RG_1LF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_3208_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_1RF---_0RA1LF_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_1LF---_0LA1RF_1LF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3208_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC1LB_1RF1RE_0RA1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC1RB_1LF1LE_0LA1LE_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3208_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RA0LD_0LE1LB_0RF0LD_0RB---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LA0RD_0RE1RB_0LF0RD_0LB---_1LB1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3208_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_0RB1RF_0LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_0LB1LF_0RC0LF_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3208_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LD_1RF---_1RA0RB_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RD_1LF---_1LA0LB_0LD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_3208_19 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RA1RD_1LB0LE_---1LF_1LD0LF_1LD0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=1010 *)
Lemma bec7_3208_20 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA1LC_---0RE_1LE1RF_0RA1RF_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA1RC_---0LE_1RE1LF_0LA1LF_1LE0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E C [1] [1] [1;0;1;1] [1;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [1;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_3208_21 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_0RE0LB_0RC1LF_1RF0RA_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B E [0] [0] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;1;0] (@nil Sym) [0] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_3208_22 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_0RE0LB_1RF0LE_0RA0LE_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B E [0] [0] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;1;0] (@nil Sym) [0] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_3208_23 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0RF_1RA1RF_0RD0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0LF_1LA1LF_0LD0RB_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [1] [0] [1;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3208_24 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_0LC1LB_0LF1RA_0RA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_0RC1RB_0RF1LA_0LA0LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
