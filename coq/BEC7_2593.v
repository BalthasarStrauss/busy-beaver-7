(* BEC7_2593.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2593) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2593_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_1LB0LC_0LG0RF_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0RD_1RB0RC_0RG0LF_1LB1LG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2593_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_1LB0LD_0LG0RF_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0RD_1RB0RD_0RG0LF_1LB1LG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2593_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LG1LD_0LE0LC_1RA1LF_0RA0LD_1RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2593_05 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RA0LD_0RE1LD_1RF0LB_1RC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LA0RD_0LE1RD_1LF0RB_1LC0LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [0] [1] [0;1;0;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;1] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2593_06 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RE1LD_0LC0LG_1RA---_0RB1RB_0LD1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2593_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RE0LD_0LC0LG_0RB1RA_0RB---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LE0RD_0RC0RG_0LB1LA_0LB---_1LB0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2593_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LC_0RE0LB_1LF0RE_1RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RC_0LE0RB_1RF0LE_1LA0LC_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2593_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LD_0RE0LC_1LF1RD_1RA1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RD_0LE0RC_1RF1LD_1LA1LE_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2593_17 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0RE0LD_1LB---_1RD0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_0LE0RD_1RB---_1LD0LB_0RC1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2593_18 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0RE1LD_1RF0LB_1RC0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_0LE1RD_1LF0RB_1LC0LD_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [1] [1;1;1;1] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;1] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2593_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0RE1RG_1LB---_1RD0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_0LE1LG_1RB---_1LD0LB_0RC1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2593_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1RD_---1LE_1LB0LE_1RB1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA1LD_---1RE_1RB0RE_1LB1LC_0RC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2593_22 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1RD_---1LE_1LB0LE_1RB1RC_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA1LD_---1RE_1RB0RE_1LB1LC_0RC0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=001 *)
Lemma bec7_2593_23 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LC_0LE1RA_---1LB_0RB0LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LD0RC_0RE1LA_---1RB_0LB0RD_0RF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [0] [0;0;0] [0;0;1] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2593_24 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0LC1LF_0RB0RA_0LC0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE0RD_0RC1RF_0LB0LA_0RC0LD_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
