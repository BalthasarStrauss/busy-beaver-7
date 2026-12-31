(* BEC7_2421.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2421) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2421_00 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD1RD_0LB0RE_1LF0RE_0LA---_0LD1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G E [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=00001 *)
Lemma bec7_2421_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1RF0LA_1LD1LA_0LB0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LG_1LF0RA_1RD1RA_0RB0LD_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G D [0] [1] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [1;1;1;1;0] (@nil Sym) [0] [1] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2421_08 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD0LF_0LF1LE_0LG1LA_---0RA_1RD1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [0] [1] [1;0] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0] [1;1] [1;0] (@nil Sym) [0] [1] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2421_12 : ~halts (TM_from_str "1RB0LE_1RC1RB_0LD1LF_---1LE_0LG1LA_1RA0RB_1RF1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [1] [0;1] [1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1;1;1] [1] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_16 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_0RF1LG_1LD1RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_0LF1RG_1RD1LA_1RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_17 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_0RF1LG_1LD1RA_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_0LF1RG_1RD1LA_1LE1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_18 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_0RF1LG_1LG1RA_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_0LF1RG_1RG1LA_1RA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_19 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_0RF1LG_1LG1RA_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_0LF1RG_1RG1LA_1RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_20 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_0RF1LG_1LG1RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_0LF1RG_1RG1LA_1RA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_21 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_0RF1LG_1LG1RA_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_0LF1RG_1RG1LA_1LE1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_22 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_1RF1LG_1LG1RA_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_1LF1RG_1RG1LA_0LA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_23 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_1RF1LG_1LG1RA_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_1LF1RG_1RG1LA_1RA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2421_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_1RF1LG_1LG1RA_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_1LF1RG_1RG1LA_1RA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
