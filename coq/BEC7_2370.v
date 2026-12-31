(* BEC7_2370.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2370) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_00 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD0LD_1LE0RD_0LF1LD_1RC1LG_---1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_01 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD0LD_1LE0RD_0LF1RB_1RC1LG_---1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_02 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD0LD_1LE0RD_0LG0RF_---1LA_1RC1LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2370_03 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LD0RG_1LF1RE_0RC---_0LA0LB_0LF0RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;0;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2370_04 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LD0RG_1LF1RE_0RC---_0LA1LB_0LF0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2370_05 : ~halts (TM_from_str "1RB0LC_1RC1LD_0LD0RG_1LF1RE_0RC---_0LA1LB_0LF1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2370_06 : ~halts (TM_from_str "1RB0LC_1RC1LD_0RD0RC_0LE1LG_0LF---_0LA1RG_1LF1LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F C [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2370_07 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD0RC_1LF1LB_1LB---_0RG1LG_0LA0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_08 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD0RE_0RA1LB_1RF1LG_0LA1LF_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_09 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD0RG_0RA1LB_1LF---_0LA0RB_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_10 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD0RG_0RA1LB_1LF---_0LA1LF_1RF0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_11 : ~halts (TM_from_str "1RB0LC_1RC1LE_0LD0RG_0RA1LB_1RF---_0LA1LF_1RF0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2370_12 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD0RG_0LE0RG_1LF---_0LA0LB_0LF0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2370_13 : ~halts (TM_from_str "1RB0LC_1RC1LE_0RD0RG_0LE0RG_1LF---_0LA1LB_0LF0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2370_14 : ~halts (TM_from_str "1RB0LC_1RC1LE_1RD1LG_0LB0RD_---1LF_0LC0LB_1LC1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2370_16 : ~halts (TM_from_str "1RB0LC_1RC1LF_0RD1LG_1RE1RG_1RF---_0LD0RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RF_0LD1RG_1LE1LG_1LF---_0RD0LF_1RC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_17 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD0RC_0LE0RG_1LB0LF_0LA1RE_---0RE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_18 : ~halts (TM_from_str "1RB0LC_1RC1LG_0LD0RE_0LA1LD_1RF0RE_0RB0RA_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2370_19 : ~halts (TM_from_str "1RB0LC_1RC1LG_0LD0RF_0RA1LE_---1LF_1RG0RF_0LA1LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2370_20 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LA1RD_0RE---_1LF1RE_1LG1RA_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LA_1RA1LD_0LE---_1RF1LE_1RG1LA_1RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2370_21 : ~halts (TM_from_str "1RB0LC_1RC1RC_0RD0LA_1LE1RF_1LA1RG_1RE0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LC_0LD0RA_1RE1LF_1RA1LG_1LE0LF_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2370_22 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LB0LF_1RE0RF_1LA0RC_0RG0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_0RB0RF_1LE0LF_1RA0LC_0LG0RC_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1111 *)
Lemma bec7_2370_23 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0LF0RE_0RD0RG_1RA---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0RF0LE_0LD0LG_1LA---_0LC0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [0] [1] [1;1;0;1] [1;1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;1;1;1] [1;1;1;0] (@nil Sym) [0] [1] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1111 *)
