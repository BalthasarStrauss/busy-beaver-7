(* BEC7_2891.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2891) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2891_00 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RG1RD_1LB1RE_1LA0RC_1RE0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1LG1LD_1RB1LE_1RA0LC_1LE0RF_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2891_01 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RG1RD_1RB1RE_1LA0RC_1RE0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LB_1LG1LD_1LB1LE_1RA0LC_1LE0RF_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2891_02 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RG1LD_0LE0LD_1RE0RA_0RD1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LC_0LG1RD_0RE0RD_1LE0LA_0LD1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2891_03 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RC0RD_1RF1LE_1RC1LD_1LA0LG_---0LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0101 *)
Lemma bec7_2891_04 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LD1LB_0RE0RA_---1RF_0LG0RD_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RD1RB_0LE0LA_---1LF_0RG0LD_1LD1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [1] [1;1;0;1] [0;1;0;1] [0;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [0;1;0;1] [1;0;1;1] [0;1;1;1] [1] [1] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2891_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RB1LB_0LA1LE_1LA0RE_1LD1LG_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2891_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG0LD_0LE1LG_0RF0LA_1LA0RB_---0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2891_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG0LD_0LE1LG_1LF0LA_1LA0RB_---0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2891_08 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD1LD_1LA0LG_0RE0RA_0LC---_1LF0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2891_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LF0RD_---1RE_0LA0RE_1LG0LC_1LA1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F E [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2891_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LE0LD_1LA1LD_0RA0RE_0LC0LG_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2891_12 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LE0LD_1LA1LD_0RA0RE_0LC1LG_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2891_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LD_0RA0RE_0LC0LD_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2891_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LD_0RA0RE_0LC0LD_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2891_15 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LD_0RA0RE_0LC0LD_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2891_16 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA1LD_0RA0RE_0LC0LD_---0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2891_17 : ~halts (TM_from_str "1RB1LF_1LC1RF_0LA0LD_1RE---_0RB1RE_1RE0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LF_0RA0RD_1LE---_0LB1LE_1LE0RG_0RE1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] [0;1] [1] [1] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2891_18 : ~halts (TM_from_str "1RB1LF_1LC1RF_1RE1LD_1LC---_0LG0RB_1LG1LE_0LA1RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2891_19 : ~halts (TM_from_str "1RB1LF_1RC---_0LC0RD_1RE0RD_0LA1LE_1LG1LE_0LE0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2891_20 : ~halts (TM_from_str "1RB1LF_1RC---_0LC0RD_1RE0RD_0LA1LE_1LG1RE_0LE0LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2891_23 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RC_0RE0LE_1LF0LB_0LA1LG_1LE1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F C [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2891_24 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0RC_0RE0LE_1LF0LB_0LA1LG_1RF1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.
