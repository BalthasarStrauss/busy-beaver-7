(* BEC7_2908.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2908) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2908_01 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RB_1RD1LE_0LF0LA_0LD---_1RD0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2908_04 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD1RA_0LE0LE_1LC0LF_1LB0LA_---0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) [1] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2908_05 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE---_0LF1LB_0LA---_1RC1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2908_07 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE---_0LF1LB_0LA1RC_1RB1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2908_08 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE---_0LF1LB_0LA1RC_1RB1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2908_09 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE---_0LF1LB_0LA1RC_1RC1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2908_11 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE---_0LF1LF_0LA0LC_1RC1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2908_12 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE---_0LF1LF_0LA0RD_1RC1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2908_13 : ~halts (TM_from_str "1RB1LG_0RC1LF_1LD0RB_1LE0RB_0LF1LB_0LA---_1RD1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2908_15 : ~halts (TM_from_str "1RB1LG_0RC1LG_1RD0RB_0LE0RE_0LA0LF_1LA---_0LA0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0111 *)
Lemma bec7_2908_16 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RE_0LE1LG_1RF1LB_0LB1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD0LE_0RE1RG_1LF1RB_0RB1LC_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [0] [1] [0;1;0;1] [0;1;1;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0111 *)
Lemma bec7_2908_17 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD0RE_0LE1LG_1RF1LB_1RB1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD0LE_0RE1RG_1LF1RB_1LB1LC_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [0] [1] [0;1;0;1] [0;1;1;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2908_18 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD1RF_0LE0LD_1LG0RB_0RB---_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD1LF_0RE0RD_1RG0LB_0LB---_0RA1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B G [0] [1] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;0;0] [0;1] [0] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2908_20 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD0RC_1RE---_1RF1RC_1LG1RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD0LC_1LE---_1LF1LC_1RG1LE_1RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=1110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=0111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2908_23 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RA_0LE1LG_1LB1LF_0LB0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LA_0RE1RG_1RB1RF_0RB0RC_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;0;1] [0;1] [1] [1] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
