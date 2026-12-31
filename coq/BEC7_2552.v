(* BEC7_2552.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2552) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2552_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD0RA_1RE0LD_0RB1RE_---1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD0LA_1LE0RD_0LB1LE_---1LG_1RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2552_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RD_1RE0LD_0RB0LC_---1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LD_1LE0RD_0LB0RC_---1LG_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2552_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RD_1RE0LD_0RB0LC_---1RG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LD_1LE0RD_0LB0RC_---1LG_1RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2552_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RD_1RE0LD_0RB0LF_---1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LD_1LE0RD_0LB0RF_---1LG_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2552_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LD1RD_1RE0LD_0RB1RE_---1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1RD1LD_1LE0RD_0LB1LE_---1LG_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2552_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1LB1RE_1RA0RE_1RG0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_1RB1LE_1LA0LE_1LG0RC_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2552_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1LB1RE_1RA0RE_1RG0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_1RB1LE_1LA0LE_1LG0RC_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2552_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1RG1RE_1RA0RE_1RC0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_1LG1LE_1LA0LE_1LC0RC_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2552_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1RG1RE_1RA0RE_1RC0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_1LG1LE_1LA0LE_1LC0RC_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2552_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1RG1RE_1RA0RE_1RE0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_1LG1LE_1LA0LE_1LE0RC_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2552_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RA1LB_1RG1RE_1RA0RE_1RE0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LA1RB_1LG1LE_1LA0LE_1LE0RC_1RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2552_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LB_0LF1LE_0LD1LE_0RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LF_1LD1RB_0RF1RE_0RD1RE_0LG1LA_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2552_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RA1LB_1LE0RE_1LF0RD_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0LA1RB_1RE0LE_1RF0LD_1LB0RF_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2552_13 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_1RE0RF_1RA1RF_0RD0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_1LE0LF_1LA1LF_0LD0RB_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A C [1] [0] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2552_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE1LD_0LC0RF_1RD0RB_1LG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE1RD_0RC0LF_1LD0LB_1RG0RE_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2552_15 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE1LD_0LC1RF_1RD0RB_0RD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE1RD_0RC1LF_1LD0LB_0LD0RC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B D [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2552_16 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE1RD_1RC0RB_1LF0LE_0LG---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE1LD_1LC0LB_1RF0RE_0RG---_0LA0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2552_17 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA1LB_1RE0RA_1RF---_1RC0LB_0LC0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2552_18 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RB1RA_1LE1RD_0LE0RF_0LB0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1LB1LA_1RE1LD_0RE0LF_0RB0LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2552_19 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RB1RA_1LE1RD_0LF0RA_0LF1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_1LB1LA_1RE1LD_0RF0LA_0RF1RC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2552_20 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RA_0RE1LG_1LF1RC_0LF0LG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RA0LA_0LE1RG_1RF1LC_0RF0RG_1LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2552_21 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RC_0LE0LB_1LF0LA_1LG1LD_1LC0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2552_22 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RC_0LE0LB_1LF1LA_1LG1LD_1LC0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)
Lemma bec7_2552_24 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RC_1LE0LB_1LF0RF_1LG0LD_0LA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.
