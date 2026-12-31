(* BEC7_2667.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2667) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2667_00 : ~halts (TM_from_str "1RB1LB_1RC1RF_1LD0LC_0LE1LC_0RA---_0RG1RG_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LF_1RD0RC_0RE1RC_0LA---_0LG1LG_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2667_01 : ~halts (TM_from_str "1RB1LB_1RC1RG_0RD1RC_0RE---_0RF0LE_1LF1LA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1LG_0LD1LC_0LE---_0LF0RE_1RF1RA_1RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2667_02 : ~halts (TM_from_str "1RB1LC_0LA---_0RC0LD_1RE0LE_1LF0RE_0LG1LF_1RD1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2667_03 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1LE_0RA1RE_1LF0LC_0LA1RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD1RE_0LA1LE_1RF0RC_0RA1LG_0LE1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A F [0] [1] [1;1;0;1] [1;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) [0] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2667_04 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1LG_0RA1RE_1LF0LC_0RG1RF_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD1RG_0LA1LE_1RF0RC_0LG1LF_1RB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A B [0] [1] [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2667_05 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1LG_0RA1RE_1RF0LC_0RG0LD_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD1RG_0LA1LE_1LF0RC_0LG0RD_1RB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A B [0] [1] [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2667_06 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1LG_0RA1RE_1RF0LC_0RG1RF_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_0LD1RG_0LA1LE_1LF0RC_0LG1LF_1RB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A B [0] [1] [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2667_07 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1RE_1LD0RC_0RF0LC_1LG0RE_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD1LE_1RD0LC_0LF0RC_1RG0LE_0RG1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2667_08 : ~halts (TM_from_str "1RB1LC_0LA0LA_0RD0LC_1LA1RE_1RF0RG_1RD1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RA_0LD0RC_1RA1LE_1LF0LG_1LD1LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=111 *)
Lemma bec7_2667_09 : ~halts (TM_from_str "1RB1LC_0LA0LB_1LD1LB_1LE1RF_1RD---_1LA0RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0RB_1RD1RB_1RE1LF_1LD---_1RA0LG_0LD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=0011 *)
Lemma bec7_2667_10 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LG_1RG1RE_0RF---_1RD1RC_1LB0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G D [0] [1] [1;0;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [1;0;1;0] (@nil Sym) [0] [1] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=0011 *)
Lemma bec7_2667_11 : ~halts (TM_from_str "1RB1LC_0LA0LB_1RD0LG_1RG1RE_0RF---_1RD1RF_1LB0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G D [0] [1] [1;0;1;1] [0;0;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [0;0;1;1] [1;0;1;0] (@nil Sym) [0] [1] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2667_12 : ~halts (TM_from_str "1RB1LC_0LA0RB_1RD1LA_1RE0RC_1LF---_1RB1LG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2667_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LE_1RA0RB_0LC0LF_1LG---_1LD0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2667_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LE_1RA0RB_0LC0LF_1LG---_1LD0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2667_15 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LE_1RA0RB_0LC0LF_1LG---_1LD0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2667_16 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LE_1RA0RB_0LC0LF_1LG---_1LD1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2667_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LE_1RA0RD_0LC0LF_1LG---_1LD0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2667_18 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB0LE_1RA0RD_0LC0LF_1LG---_1LD1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2667_19 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LF_1RB1RE_1RD1LB_---0LG_1LE0LC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C E [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2667_20 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LE_1RA0RD_0LF0LA_0RD0LG_---0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2667_23 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LE_1RA0RD_0LF0LA_1RD1LG_---0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A A [0] [1] [0;0;1;1] [0;0;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;0] [1] [0] [1] A A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=1000 *)
Lemma bec7_2667_24 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LE_1RA0RD_0LF0LA_1RD1LG_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [0] [1] [1;0;0;1] [1;0;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;0;0] [1;1] [0] [1] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
