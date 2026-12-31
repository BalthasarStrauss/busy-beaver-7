(* BEC7_2739.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2739) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2739_00 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RG0LD_0RE0LC_1RF0RB_0LB1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LG0RD_0LE0RC_1LF0LB_0RB1LD_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2739_01 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RG0LD_0RE0LC_1RF0RC_0LB1RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LG0RD_0LE0RC_1LF0LC_0RB1LD_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2739_02 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RG0LD_0RE0LC_1RF0RC_0LB1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LG0RD_0LE0RC_1LF0LC_0RB1LD_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2739_03 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RG1LD_0RE0RF_1LB0RB_---0LG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LG1RD_0LE0LF_1RB0LB_---0RG_0RC1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_04 : ~halts (TM_from_str "1RB1LE_1LC1RC_0LA0RD_1RC0RD_1LF0LG_1LA1LA_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_05 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD0RC_0LA0RC_1LF0LG_1LA1LA_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_06 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD0RC_0LA1LB_1LF0LG_1LA1LA_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_---0RB_0LA0RD_1LF0LG_1LA1LA_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA0RD_1RC0RD_1LF0LG_1LA1LA_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_09 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LE0RB_0LA0RD_1LF0LC_1LA0LG_---1RF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_10 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LE0RB_0LA0RD_1LF0LC_1LA1LG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_11 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0RB_0LA0RD_0LF0LG_0RB0RB_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA0RB_0LA0RD_0LF0LG_1RE0RB_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LE0RB_0LA0RD_1LF0LG_1LA0LC_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_2739_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RB1LC_0RC1RA_---0LF_0LG1LE_1LD0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F B [0] [1] [0;1;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;0;1] [1;0;0] (@nil Sym) [0] [1] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2739_15 : ~halts (TM_from_str "1RB1LE_1LC1RD_1RD0RC_0LA0RC_1LF0LG_1LA1LA_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2739_16 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RB1LD_1LC---_1LG1LF_0LG0RB_0LA1RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2739_17 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RD1LB_0LF0RB_1LF1LD_0LA1RG_---1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B E [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2739_18 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD1LB_1RA0RE_0RF1RD_1RB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD1RB_1LA0LE_0LF1LD_1LB0RG_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2739_19 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD1LB_1RA0RE_0RF1RD_1RB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD1RB_1LA0LE_0LF1LD_1LB0RG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2739_20 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD1LB_1RA0RE_0RG1RD_1RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD1RB_1LA0LE_0LG1LD_1LB0RC_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2739_21 : ~halts (TM_from_str "1RB1LE_1LC1RF_1LD1LB_1RA0RE_1RG1RD_1RB0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LF_1RD1RB_1LA0LE_1LG1LD_1LB0RC_0LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2739_22 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_0RE1LC_---1RF_1RA0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_0LE1RC_---1LF_1LA0LG_1LB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2739_23 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LE1LD_0LC1RF_1RD0RB_0RD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1RE1RD_0RC1LF_1LD0LB_0LD0RC_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B D [1] [1] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2739_24 : ~halts (TM_from_str "1RB1LE_1RC---_0LD0RC_0RF0LA_0LA1LG_1LE0LB_1LF0RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
