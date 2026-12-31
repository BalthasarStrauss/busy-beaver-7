(* BEC7_2392.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2392) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=1010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2392_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1LE_0LG1LE_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1RE_0RG1RE_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2392_03 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_0RE0RG_1LF1RA_1LA0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_0LE0LG_1RF1LA_1RA0LA_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2392_06 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_0RE1LF_1LC1RA_0LG1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_0LE1RF_1RC1LA_0RG1RA_---0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B F [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=11010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2392_08 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_0RE1LF_1LC1RA_1LG1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_0LE1RF_1RC1LA_1RG1RA_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B F [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=11010 *)
Lemma bec7_2392_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_0RE1LF_1LC1RA_1LG1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_0LE1RF_1RC1LA_1RG1RA_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C D [1] [0] [1;1;1;1;0] [1;1;0;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;1;0] [1;1;0;1;0] [1;1;1;0;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2392_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_1RE0RG_1LF1RA_1LA1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_1LE0LG_1RF1LA_1RA1RA_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2392_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_1RE1LF_1LF1RA_0LG1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_1LE1RF_1RF1LA_0RG1RA_---1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B F [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=11010 *)
Lemma bec7_2392_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_1RE1LF_1LF1RA_1LG1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_1LE1RF_1RF1LA_1RG1RA_---0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C D [1] [0] [1;1;1;1;0] [1;1;0;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;1;0] [1;1;0;1;0] [1;1;1;0;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2392_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_1RE1LF_1LF1RA_1LG1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_1LE1RF_1RF1LA_1RG1RA_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B F [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=11010 *)
Lemma bec7_2392_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RE_1RE1LF_1LF1RA_1LG1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LE_1LE1RF_1RF1LA_1RG1RA_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C D [1] [0] [1;1;1;1;0] [1;1;0;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;1;0] [1;1;0;1;0] [1;1;1;0;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2392_17 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RF_1RE1LG_0LC---_1LC1RA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LF_1LE1RG_0RC---_1RC1LA_1RA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2392_19 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RF_1RE1LG_0LC---_1LC1RA_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LF_1LE1RG_0RC---_1RC1LA_1LD1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2392_21 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RF_1RE1LG_0LC---_1LG1RA_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LF_1LE1RG_0RC---_1RG1LA_1RA0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2392_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RF_1RE1LG_0LC---_1LG1RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LF_1LE1RG_0RC---_1RG1LA_1RA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2392_24 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RG_0RE1LF_1LC---_0RA1LA_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LG_0LE1RF_1RC---_0LA1RA_0RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
