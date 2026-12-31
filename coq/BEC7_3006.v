(* BEC7_3006.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3006) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3006_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RA_1RE0LD_1LF1RD_0RG1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LA_1LE0RD_1RF1LD_0LG1RB_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3006_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RA_1RE0LD_1LF1RG_0RB1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LA_1LE0RD_1RF1LG_0LB1RB_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G D [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3006_02 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RA_1RE0LD_1LF1RG_0RB1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LA_1LE0RD_1RF1LG_0LB1RB_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3006_03 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE0LC_1RB0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE0RC_1LB0RE_0RC0LG_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3006_04 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1RE0LD_1LF1RD_0RG1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1LE0RD_1RF1LD_0LG1RB_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_3006_05 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD0RF_0LE1LD_1LB1LD_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD0LF_0RE1RD_1RB1RD_1LG0LE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F D [1] [1] [1;1;1] [0;1;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] [0;1] [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3006_06 : ~halts (TM_from_str "1RB1RF_0RC1RF_0RD---_1LE1RB_1LF0LE_0RG1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LF_0LD---_1RE1LB_1RF0RE_0LG1RG_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3006_07 : ~halts (TM_from_str "1RB1RF_0RC1RG_0RD1LF_1LE1RD_0LF1RC_1RA0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_0LD1RF_1RE1LD_0RF1LC_1LA0RE_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3006_08 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1RE0LD_1LF1RD_0RB1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1LE0RD_1RF1LD_0LB1RB_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_3006_09 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1RE0LD_1LF1RD_0RB1LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1LE0RD_1RF1LD_0LB1RB_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3006_10 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LA0LD_1LE0LF_0RA1LC_1RE0LG_---0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [1] [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3006_11 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LC_0RE0LA_1LB1RA_1RD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB0RC_1LD0RC_0LE0RA_1RB1LA_1LD0LG_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3006_12 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LC_0RE1RD_1LB1RA_1RD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB0RC_1LD0RC_0LE1LD_1RB1LA_1LD0LG_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3006_13 : ~halts (TM_from_str "1RB1RF_1LB1LC_0RD0LA_1RE1RD_1LB0RG_0LC---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0LD0RA_1LE1LD_1RB0LG_0RC---_1LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_3006_17 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LD_0RE1RD_0RF1RA_1LG0RC_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RD1RD_0LE1LD_0LF1LA_1RG0LC_0RG0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [0] [0] [0;0] [0;1] [0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=111 *)
Lemma bec7_3006_18 : ~halts (TM_from_str "1RB1RF_1LC---_0RA0LD_0LE0LD_0LB1LB_1LE0RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LA0RD_0RE0RD_0RB1RB_1RE0LG_0LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G D [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3006_19 : ~halts (TM_from_str "1RB1RF_1LC---_0RC1LD_0LE0LC_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LC1RD_0RE0RC_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3006_20 : ~halts (TM_from_str "1RB1RF_1LC---_0RC1LD_0LE0LE_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LC1RD_0RE0RE_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] (@nil Sym) [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3006_21 : ~halts (TM_from_str "1RB1RF_1LC---_0RC1LD_0LE0RC_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LC1RD_0RE0LC_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3006_22 : ~halts (TM_from_str "1RB1RF_1LC---_0RC1LD_0LE0RE_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LC1RD_0RE0LE_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3006_23 : ~halts (TM_from_str "1RB1RF_1LC---_0RC1LD_1RC0LE_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LC1RD_1LC0RE_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] (@nil Sym) [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3006_24 : ~halts (TM_from_str "1RB1RF_1LC---_0RD1LD_0LE0LC_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LD1RD_0RE0RC_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] (@nil Sym) [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
