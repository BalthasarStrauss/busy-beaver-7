(* BEC7_2343.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2343) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2343_00 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LC_1RE0RA_---1RF_1LG0RF_0RD1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2343_01 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LC_1RE0RA_---1RF_1RB0RG_0RA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2343_02 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LC_1RE0RA_---1RF_1RB0RG_0RF0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2343_03 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LC_1RE0RA_---1RF_1RB0RG_0RF1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2343_04 : ~halts (TM_from_str "1RB0LC_0LA0RE_1LD0RB_1LA1RG_1RD1RF_0RD---_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LE_1RD0LB_1RA1LG_1LD1LF_0LD---_1LD1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=1100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_06 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0LE_1LA1LG_1RB1RF_0RE1RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_07 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0LE_1LE1LG_1RB1RF_0RE1RF_---1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [1] [1;1;1] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_08 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD0LF_1LA1LG_0RF1RE_1RB1RE_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_09 : ~halts (TM_from_str "1RB0LC_0LA1LF_1LD0LE_1LE1LG_1RB1RF_0RE1RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2343_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_0LD1LE_1LA0RD_1RD0LF_---0LG_0LF1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2343_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_0RE---_1RB0RE_0LG0RA_0RC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2343_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_0RE---_1RB0RE_0LG0RE_0RC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2343_13 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0LF_0RE---_1RB0RE_0LG1LA_0RC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2343_14 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LE_1LA0RD_1LF0RC_1LC1LG_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2343_15 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LE_1LA0RD_1LF1LF_1LC1LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2343_16 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LE_1LA0RD_1LF1LG_0RE---_1LC1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2343_17 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA1LE_1LA0RD_1RC1LF_1LC1LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_20 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LE_1LA1LG_1RB1RF_0RE1LB_---1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C F [1] [1] [1;1;1] [0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_21 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LE_1LA1LG_1RB1RF_0RE1RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_22 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LE_1LE1LG_1RB1RF_0RE1LB_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_23 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LE_1LE1LG_1RB1RF_0RE1RF_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2343_24 : ~halts (TM_from_str "1RB0LC_0LA1RE_1LD0LF_1LA1LG_0RF1RE_1RB1RE_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.
