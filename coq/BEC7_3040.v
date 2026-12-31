(* BEC7_3040.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3040) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_1RE0LC_0LF0RA_1RA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_1LE0RC_0RF0LA_1LA1RB_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_1RE0LD_0LF0RA_1RA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LE0RD_1LE0RD_0RF0LA_1LA1RB_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3040_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RG1LD_0RB0LF_1LF0LF_0RD0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1LG1RD_0LB0RF_1RF0RF_0LD0RE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_3040_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD0RD_1LE0RB_0RF0LE_1RC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD0LD_1RE0LB_0LF0RE_1LC1RG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G E [1] [0] [0;0;0;0] [0;1;0;1] [0;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_3040_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_1LB0LC_0RF---_1LG0RA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE0RD_1RB0RC_0LF---_1RG0LA_1LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_3040_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RE0LD_1LB0LC_---1LF_1LG0RA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_0LE0RD_1RB0RC_---1RF_1RG0LA_1LA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3040_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RD_1RF0LE_0RA1LC_1RE0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LD_1LF0RE_0LA1RC_1LE0LA_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE1RD_1LC1RC_0RF0LE_0LG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE1LD_1RC1LC_0LF0RE_0RG1LA_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE1RD_1LC1RC_0RF0LE_1LC1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE1LD_1RC1LC_0LF0RE_1RC1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE1RD_1RC0LC_0RF0LE_0LG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE1LD_1LC0RC_0LF0RE_0RG1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE1RD_1RC0LC_0RF0LE_1LC1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE1LD_1LC0RC_0LF0RE_1RC1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE1RD_1RC1RC_0RF0LE_1LC1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE1LD_1LC1LC_0LF0RE_1RC1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_3040_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_1LE0LF_1RA1LB_0LE1RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD0RC_1RE0RF_1LA1RB_0RE1LE_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_3040_15 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD0LC_1LE0LF_1RA1LB_0LF1RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD0RC_1RE0RF_1LA1RB_0RF1LE_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_1RB0RE_1RB1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_1LB0LE_1LB1LA_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LB1RF_1RB1LD_0LC0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_1RB1LF_1LB1RD_0RC0LA_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LB1RF_1RB1LD_0LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_1RB1LF_1LB1RD_0RC0LA_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=111 *)
Lemma bec7_3040_22 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF1RD_0LF0LE_1LD0LC_1RA1LD_0RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [0] [1;1;0] [1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;1;1] [0;0;1] (@nil Sym) [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF1RD_1RA1LE_1LB0LE_0LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LF1LD_1LA1RE_1RB0RE_0RD0LA_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3040_24 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RF1RD_1RB1LE_1LB0LE_0LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LF1LD_1LB1RE_1RB0RE_0RC0LA_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
