(* BEC7_2539.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2539) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2539_00 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1LE_0LD1LE_0LC0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1RE_0RD1RE_0RC0LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2539_01 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1RC_0LC1LE_---0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1LC_0RC1RE_---0LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2539_02 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1RC_0LC1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1LC_0RC1RE_0LA0RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2539_03 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1RE_0LC1LE_---0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1LE_0RC1RE_---0LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2539_04 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD1LE_0RF1RE_0LC1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD1RE_0LF1LE_0RC1RE_0LA0RD_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A E [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)
Lemma bec7_2539_05 : ~halts (TM_from_str "1RB0RD_0LB1LC_1RA1LE_1RC1RE_1LG0RF_0RE1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RB1RC_1LA1RE_1LC1LE_1RG0LF_0LE1LF_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2539_07 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1RA1RE_0RF0LC_1LD1RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RD1RC_1LA1LE_0LF0RC_1RD1LG_0LA0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D D [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2539_08 : ~halts (TM_from_str "1RB0RD_0LC---_1LD1LC_1RA1RE_0RF0LC_1LD1RG_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RD1RC_1LA1LE_0LF0RC_1RD1LG_0LA0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D D [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2539_10 : ~halts (TM_from_str "1RB0RD_0LC---_1LF1RD_1LE1RC_0LE0LC_1RG0RA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RF1LD_1RE1LC_0RE0RC_1LG0LA_1RD1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2539_11 : ~halts (TM_from_str "1RB0RD_0LC---_1LF1RD_1LE1RC_0LE0LC_1RG0RA_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RF1LD_1RE1LC_0RE0RC_1LG0LA_1LD1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2539_12 : ~halts (TM_from_str "1RB0RD_0LC---_1LG1RD_1LE0RC_1RF0LE_1LG0RA_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RG1LD_1RE0LC_1LF0RE_1RG0LA_1LC1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2539_13 : ~halts (TM_from_str "1RB0RD_0LC0LB_0RE0LD_0LE0RA_0RF---_1LG1RF_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RB_0LE0RD_0RE0LA_0LF---_1RG1LF_1RB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2539_14 : ~halts (TM_from_str "1RB0RD_0LC0LG_0LD1LC_1RE0RA_1RF0RB_0LD0RD_---1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2539_15 : ~halts (TM_from_str "1RB0RD_0LC0LG_1LF1RD_0RE0RF_1LC1RG_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0RG_1RF1LD_0LE0LF_1RC1LG_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=8 qL=1 d1=1010 *)
Lemma bec7_2539_16 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE1RD_1LB1RF_1RD0LE_1RG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_1RE1LD_1RB1LF_1LD0RE_1LG---_1LB1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 8%nat G E [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=8 qL=1 d1=1010 *)
Lemma bec7_2539_17 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE1RD_1LB1RF_1RD0LE_1RG---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_1RE1LD_1RB1LF_1LD0RE_1LG---_1LB1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 8%nat G E [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=7 qL=1 d1=101 *)
Lemma bec7_2539_18 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE1RD_1LB1RF_1RD0LE_1RG0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_1RE1LD_1RB1LF_1LD0RE_1LG0RE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 7%nat A E [1] [0] [0;0;0] [1;0;1] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;1] [1;1;1] [1;0;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0010 *)
Lemma bec7_2539_21 : ~halts (TM_from_str "1RB0RD_0LC0RC_---1LD_0RE1LF_1RG1RA_0LA0LF_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_---1RD_0LE1RF_1LG1LA_0RA0RF_1LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E A [0] [0] [0;1;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2539_22 : ~halts (TM_from_str "1RB0RD_0LC0RC_---1LD_1RE1LF_0RG1RA_0LF0LA_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_---1RD_1LE1RF_0LG1LA_0RF0RA_1LA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E A [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [0;1;0;1] (@nil Sym) [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2539_23 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LD1LC_1RA0LF_0LD0RE_0RC1LG_1LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2539_24 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LD1LC_1RA0LF_0LD0RE_0RE1LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
