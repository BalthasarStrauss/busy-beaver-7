(* BEC7_2678.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2678) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2678_00 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0RA_0LE0LC_0RB0LB_0RG---_1RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2678_01 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LB_1LE---_1LB0RG_0LF0RE_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RB_1RE---_1RB0LG_0RF0LE_1RF1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2678_02 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD1RD_0RE0LA_0RF1RE_1RB0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD1LD_0LE0RA_0LF1LE_1LB0LG_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2678_03 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RC0LD_0LC1LE_1LD1LA_1RG0RB_1RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A F [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2678_04 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LC_1LA0RE_1RG0RF_1LC0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RC_1RA0LE_1LG0LF_1RC0LB_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2678_05 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LC_1LA0RE_1RG0RF_1LC0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RC_1RA0LE_1LG0LF_1RC0LB_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2678_06 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LC_1LA0RE_1RG0RF_1LC0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RC_1RA0LE_1LG0LF_1RC0LB_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2678_07 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD---_1LE0LD_0RF0RG_0LA0RA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD---_1RE0RD_0LF0LG_0RA0LA_0LE0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2678_09 : ~halts (TM_from_str "1RB1LC_1LB0RC_0RB1LD_0LE1LF_1RC0LA_0LG1LA_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E B [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2678_12 : ~halts (TM_from_str "1RB1LC_1LB1LA_1LD0LG_0RE1RD_1RF0RD_0RB---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RA_1RD0RG_0LE1LD_1LF0LD_0LB---_1RC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2678_13 : ~halts (TM_from_str "1RB1LC_1LB1LC_1LD0LC_1LE1RA_0RF1RE_1RG0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1RC_1RD0RC_1RE1LA_0LF1LE_1LG0LE_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E C [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2678_14 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RG0RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LG0LE_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2678_15 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LG0LF_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2678_16 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_0RE0LC_1RE0RF_1RG1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_0LE0RC_1LE0LF_1LG1RD_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2678_17 : ~halts (TM_from_str "1RB1LC_1LC---_0RD0LC_1LB1RE_1RG1RF_0RG0LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0LD0RC_1RB1LE_1LG1LF_0LG0RC_1LC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2678_18 : ~halts (TM_from_str "1RB1LC_1LC---_0RD0LC_1LB1RE_1RG1RF_0RG0RD_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_0LD0RC_1RB1LE_1LG1LF_0LG0LD_1LC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2678_19 : ~halts (TM_from_str "1RB1LC_1LC---_1RA1LD_1RE0LA_1RG0LF_1RC1RD_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LA1RD_1LE0RA_1LG0RF_1LC1LD_0LC0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat E C [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2678_20 : ~halts (TM_from_str "1RB1LC_1LC0LA_0RD0LC_1LA1RE_1RF0RG_1RD1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RA_0LD0RC_1RA1LE_1LF0LG_1LD1LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2678_22 : ~halts (TM_from_str "1RB1LC_1LC0LB_0RD0LB_1LA1RE_1RF0RG_1RD1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0RB_0LD0RB_1RA1LE_1LF0LG_1LD1LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
