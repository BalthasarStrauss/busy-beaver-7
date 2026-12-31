(* BEC7_3027.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3027) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3027_00 : ~halts (TM_from_str "1RB1RG_0LC0LF_0RD1RC_1LE0RA_1LF1RB_0RC1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_0LD1LC_1RE0LA_1RF1LB_0LC1RE_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3027_05 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RA1LD_1LE1RE_1RF0LC_1RC0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LB_0LA1RD_1RE1LE_1LF0RC_1LC0LD_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3027_06 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RA1LD_1LE1RE_1RF0LC_1RC0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LB_0LA1RD_1RE1LE_1LF0RC_1LC0LD_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3027_07 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LF1LD_1LE---_1LB1LA_0RA0LG_0RE0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_3027_08 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RA1LD_1LE0RC_0RF1LF_1LA0LF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_3027_09 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RA1LD_1LE1LE_0RF1LF_1LA0LF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_3027_10 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RA1LD_1LE1LF_1LB0LA_0LE1LG_0LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_3027_11 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RA1LD_1RC1LE_0RF1LF_1LA0LF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3027_12 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RA1RD_1LE1LB_1RB0LF_0RC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LB_1LA1LD_1RE1RB_1LB0RF_0LC0RE_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_3027_14 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RF1LD_1LE0LF_1LB1LA_0RE0LA_---0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=00001 *)
Lemma bec7_3027_15 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RG1LD_1LE---_1LF0LB_0LB0RB_0RA0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0;1;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0;1] [0;0;0;0;1] [0;0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=00001 *)
Lemma bec7_3027_16 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RG1LD_1LE---_1LF0LB_0LB0RB_0RA0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D B [1] [0] [0;0;1;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0;1] [0;0;0;0;1] [0;0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=00001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_3027_20 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RC1LD_0LE1LB_1RA0LF_1LE0LF_0RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_3027_21 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RC1LD_0LE1LB_1RA0LF_1LE1RD_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F C [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_3027_22 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD0LC_0LE1RB_0RA0RF_1LB---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_1RD0RC_0RE1LB_0LA0LF_1RB---_1LC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_3027_23 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LD0LC_0LE1RB_0RA1RF_1LC---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LE_1RD0RC_0RE1LB_0LA1LF_1RC---_1LC0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_3027_24 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RA0LD_1LB1LF_0RB---_1LA0LF_0LD1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
