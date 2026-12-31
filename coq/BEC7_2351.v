(* BEC7_2351.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2351) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2351_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1RE_0RC1RD_0LA0RF_1RG---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1LE_0LC1LD_0RA0LF_1LG---_1RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2351_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB1RE_0RC1RD_0LA0RF_1RG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB1LE_0LC1LD_0RA0LF_1LG---_1LD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=0100 *)
Lemma bec7_2351_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0LC_1RE1LA_1RA0RF_0RB1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0RC_1LE1RA_1LA0LF_0LB1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A C [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=0100 *)
Lemma bec7_2351_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0LC_1RE1LA_1RA0RF_1RD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0RC_1LE1RA_1LA0LF_1LD1LG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A C [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2351_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LE_0LC0RD_1LF0LF_1RG1LE_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2351_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RD_0LE0RB_1LF0RE_1LA1LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2351_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_0LE0RB_1LF0RE_1LA1LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2351_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1LE0RB_1RA0RC_1LA1LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2351_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1LE0RB_1RA1LA_1LA1LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=100 *)
Lemma bec7_2351_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LE_0LE---_1LF0LB_0RG0LC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RE_0RE---_1RF0RB_0LG0RC_1LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [1;1;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2351_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1LB1RF_---1RF_1RG0RF_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RC_1RB1LF_---1LF_1LG0LF_1LC0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2351_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1RE---_0LG1RF_1RA0RC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RC_1LE---_0RG1LF_1LA0LC_0RE1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2351_16 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LC_1RE---_0LG1RF_1RA0RC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_0LD0RC_1LE---_0RG1LF_1LA0LC_1LA1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2351_17 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LG_1LB1RA_0LF0RB_1LC---_0LC0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2351_18 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LG_1LB1RA_0LF0RE_1LC---_1LB0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2351_19 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1RF_1LC1LB_0LD0RB_0LG1LF_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_2351_20 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1RB1LB_1LF1RD_1LC---_1RC0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B D [1] [1] [0;0;0;0;0] [0;1;0;0;0] [1;1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=0100 *)
Lemma bec7_2351_24 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RB_1LB0LF_1RC0RE_0LA0LG_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
