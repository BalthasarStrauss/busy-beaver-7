(* BEC7_2677.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2677) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2677_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB1LB_1RA0RE_1RG1RF_0RG0RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB1RB_1LA0LE_1LG1LF_0LG0LD_---1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F C [1] [1] [1;0;1] [1;1;1] [1;1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [1;1;1] [0;0;1] [1;1;1;1] [1] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2677_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RB0LA_1RE0LG_0LF0RE_1RC---_1LE0LC") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2677_02 : ~halts (TM_from_str "1RB1LC_1LA1LE_0LD0LF_1RA1RB_1RD0RE_0LA0LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2677_03 : ~halts (TM_from_str "1RB1LC_1LA1LE_1LD0LB_1LA0LC_---1RF_1RG0RF_1LD1RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2677_04 : ~halts (TM_from_str "1RB1LC_1LA1RA_0RB1RD_1LE0RD_0RC0LF_0LE1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LA_0LB1LD_1RE0LD_0LC0RF_0RE1RG_1RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2677_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RB0LD_1RE1LD_0RF0LC_0RE1LG_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2677_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RA0LD_1RE1LD_0RF0LC_0RE1LG_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2677_07 : ~halts (TM_from_str "1RB1LC_1LA1RC_1RD0LA_1LF0RE_0LB0RD_1LG1LF_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2677_08 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA---_1LF1LE_0LF0RB_0LG1RF_1RB1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2677_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA---_1LF1LE_0LF0RB_0LG1RF_1RC1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2677_10 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RA0LC_0RF0RE_0RD---_1LC0RG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1LA0RC_0LF0LE_0LD---_1RC0LG_0RB0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2677_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RA0LC_0RF0RE_0RD---_1LC0RG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1LA0RC_0LF0LE_0LD---_1RC0LG_0RB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F C [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2677_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LC_0LD1LE_1RC0RF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RC_0RD1RE_1LC0LF_---1LG_1LE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2677_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LC_0LF0RE_1RF---_1RG0LD_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RC_0RF0LE_1LF---_1LG0RD_1LC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2677_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LF_1RE0RB_1RF---_0LC1LG_1LF1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G B [1] [0] [1;0;1;1] [1;1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [1;1;1;1] [0;1;1;1] (@nil Sym) [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2677_16 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1LE0RD_1RB0LF_1LG0LC_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2677_17 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1LE0RD_1RB0LF_1LG0LC_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2677_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1LE0RD_1RB0LF_1LG0LC_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2677_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1LE0RD_1RB0LF_1LG0LC_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2677_20 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LG_1RE---_1RF0RE_0LF1LB_0LC1RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2677_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RC0LD_1RA0LG_1RF0RA_0LC---_1RC1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2677_22 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LC_0RD1RA_0RG0RF_0RE1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RC_0LD1LA_0LG0LF_0LE1RA_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_2677_23 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0RD_0LE0LG_1RF0RE_1RC---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0LD_0RE0RG_1LF0LE_1LC---_0LA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D G [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2677_24 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD---_1LE0RB_1LF0LE_0RG1LD_0LB1LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F F [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.
