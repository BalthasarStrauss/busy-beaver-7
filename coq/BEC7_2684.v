(* BEC7_2684.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2684) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2684_01 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LE1LC_0LF0RE_1RA1LG_---0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2684_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_1LA0LG_1RF0RB_0RG1RB_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2684_03 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_1LA0LG_1RF0RB_1LD1RB_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2684_04 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_1LA0LG_1RF0RB_1RG1RB_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2684_05 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA1RD_1RF0LA_1RA1RF_1RB0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA1LD_1LF0RA_1LA1LF_1LB0LG_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2684_06 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA1RD_1RG0LA_1RF1RF_1RB0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA1LD_1LG0RA_1LF1LF_1LB0LB_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2684_07 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA1RD_1RG0LA_1RF1RF_1RB0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA1LD_1LG0RA_1LF1LF_1LB0LB_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2684_10 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD1RG_1LA0LD_0RC1RF_1LE0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD1LG_1RA0RD_0LC1LF_1RE0LF_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2684_11 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0LF_1LE1RC_0RG1RA_---1LD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0RF_1RE1LC_0LG1LA_---1RD_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2684_12 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0LD_1LE0LG_1RF1RC_---1RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA0RD_1RE0RG_1LF1LC_---1LA_0RC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2684_13 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0RD_0LE0LD_1LA1LG_1RA0RB_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2684_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1RD_0LA0LE_1RA0LC_1RG0RB_1RE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2684_15 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1RD_0LC0LE_0LA0LD_0RG0RB_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1110 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=0100 *)
Lemma bec7_2684_19 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_1LC0RA_1LA0LE_1RA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RE_1RC0LA_1RA0RE_1LA1LG_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2684_21 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LG_0RE1RF_1LC---_1RG0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RG_0LE1LF_1RC---_1LG0LA_1RA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2684_22 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LG_1RE1RF_1LF---_1RG0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RG_1LE1LF_1RF---_1LG0LA_1RA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2684_23 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LG_1RE1RF_1RF---_1RG0RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RG_1LE1LF_1LF---_1LG0LA_1RA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
