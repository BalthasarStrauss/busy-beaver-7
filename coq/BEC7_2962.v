(* BEC7_2962.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2962) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2962_00 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LC0LD_0RE0LG_0RB---_1LB1RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RC0RD_0LE0RG_0LB---_1RB1LA_0RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A G [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2962_01 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LC0LD_0RE0LG_0RB---_1RA0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RC0RD_0LE0RG_0LB---_1LA0RB_0RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A G [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2962_02 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LC0LD_0RE0LG_0RB---_1RA1RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RC0RD_0LE0RG_0LB---_1LA1LA_0RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A G [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2962_04 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0LG_1LA1LE_0LF0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD0RG_1RA1RE_0RF0RE_0LG1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2962_05 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RC_1LA1LE_0LF0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD0LC_1RA1RE_0RF0RE_0LG1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2962_06 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD0RE_1LA1LE_0LF0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD0LE_1RA1RE_0RF0RE_0LG1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2962_08 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1LF_1RE0LC_0RA1LF_0LD0LF_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D A [0] [0] [0;1;1;0] [1;1;1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [1;1;1;0] [0;1;0;0] [1] [0] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2962_10 : ~halts (TM_from_str "1RB1RD_1LC---_1RA1LB_0LF1LE_1LC0RE_0LA1LG_1LF1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2962_11 : ~halts (TM_from_str "1RB1RD_1LC---_1RC1RA_1RE0RD_1RF0RD_0LG1LF_1LB0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2962_12 : ~halts (TM_from_str "1RB1RD_1LC---_1RC1RA_1RE0RD_1RF1LA_0LG1LF_1LB0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_2962_13 : ~halts (TM_from_str "1RB1RD_1LC0LB_0LA1RA_1LB0LE_0RF0RE_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0RA1LA_1RB0RE_0LF0LE_1LG---_1LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B B [1] [0] [1;1;0;0;0] [0;1;0;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0;0] [0;1;0;0;0] [1;1;0;0;1] [0;1] [1] [0] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2962_17 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0RD_0RF1LE_1RC0LG_1LB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0LD_0LF1RE_1LC0RG_1RB1LA_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2962_18 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA0RD_0RF1LE_1RC1LG_1LB1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA0LD_0LF1RE_1LC1RG_1RB1LA_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2962_19 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE---_1RG0RF_1RG0RD_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA0RB_1LE---_1LG0LF_1LG0LD_0LA0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2962_20 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE---_1RG0RF_1RG0RD_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA0RB_1LE---_1LG0LF_1LG0LD_0LA1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2962_21 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RD1RA_1LE0LG_0RC1LF_1RD0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LD1LA_1RE0RG_0LC1RF_1LD0RF_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2962_22 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RG1RA_1LE0RC_---1LF_1RD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LG1LA_1RE0LC_---1RF_1LD0RF_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2962_23 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RG1RA_1LE0RC_0RD1LF_1RD0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LG1LA_1RE0LC_0LD1RF_1LD0RF_1RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2962_24 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RG1RA_1LE0RC_---1LF_1RD0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_1LG1LA_1RE0LC_---1RF_1LD0RF_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
