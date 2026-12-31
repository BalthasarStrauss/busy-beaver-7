(* BEC7_2947.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2947) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2947_00 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RF1RD_1LE0RD_1RC1LB_1RA0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LG_0LF1LD_1RE0LD_1LC1RB_1LA0LD_---0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_01 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LD0LC_0LE0RD_0RF---_1LA1LF_0LF0RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2947_02 : ~halts (TM_from_str "1RB1RC_0LC1RG_1LG0LD_0LE1LF_0RF---_1LC1LB_1LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2947_03 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF1LD_1LE0LF_0RA0LE_1RE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LG_1LF1RD_1RE0RF_0LA0RE_1LE0LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2947_04 : ~halts (TM_from_str "1RB1RC_0LC1RG_1RF1LD_1LE1LC_0RA0LE_1RE0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1LG_1LF1RD_1RE1RC_0LA0RE_1LE0LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_05 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1LD_1LE1RA_1LF0LB_0LA0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0LD1RD_1RE1LA_1RF0RB_0RA0RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1LF_1LE0RA_1LC0LE_1RG0LE_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0LD1RF_1RE0LA_1RC0RE_1LG0RE_1LE1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1LF_1LE1RA_0LF0LG_1RE1RD_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0LD1RF_1RE1LA_0RF0RG_1LE1LD_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_08 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RC_1LE1RA_1LF0LB_1LE0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0LD1LC_1RE1LA_1RF0RB_1RE0RG_1RC0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2947_09 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0LD_1LE0LA_1RF0LB_0RG0RF_1LG0LD") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=11 *)
Lemma bec7_2947_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RE_1LE0LD_1RF1LC_1RG1RG_0RG0RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=100 *)
Lemma bec7_2947_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RG_1LE0LD_1RF1LC_1RC1RA_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LG_1RE0RD_1LF1RC_1LC1LA_0LC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2947_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1LF_1LE0LA_1RF0LB_0RG0RF_1LG0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2947_13 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_1RA0LE_0RD0LF_0LE0RC_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LG_1LA0RE_0LD0RF_0RE0LC_1RG0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [0;1;0;1] [0;1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2947_14 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RF_0RE0LA_1LF1RA_1LG0RG_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LF_0LE0RA_1RF1LA_1RG0LG_1LD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=110 *)
Lemma bec7_2947_15 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD0RE_1RA1LB_1RF0LF_0LG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD0LE_1LA1RB_1LF0RF_0RG---_1LD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C B [0] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_16 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RE_1LB---_0RF1LA_0LB0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD1LE_1RB---_0LF1RA_0RB0LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_17 : ~halts (TM_from_str "1RB1RC_0RC0LB_1LD1RE_1LB---_0RF1LA_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RB_1RD1LE_1RB---_0LF1RA_1RD0LG_1LB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2947_18 : ~halts (TM_from_str "1RB1RC_0RC0LC_0RD0LG_1RE1RA_0LE1LF_1LG---_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_0LD0RG_1LE1LA_0RE1RF_1RG---_0RB1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2947_19 : ~halts (TM_from_str "1RB1RC_0RC0LC_0RD0LG_1RE1RA_0LF---_1LG1LF_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RC_0LD0RG_1LE1LA_0RF---_1RG1RF_0RB1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_20 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RF_1LE1RA_0RF0LG_---1LD_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_0LD1LF_1RE1LA_0LF0RG_---1RD_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_21 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_1LE1RA_1LE0LF_1LC0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_0LD1LG_1RE1LA_1RE0RF_1RC0RF_---1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_22 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_1LE1RA_1LE0LF_1LC0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_0LD1LG_1RE1LA_1RE0RF_1RC0RF_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2947_23 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1RF_0RA1LE_0LB0RG_0LB0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD1LF_0LA1RE_0RB0LG_0RB0LC_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;0] [1;1] [0] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2947_24 : ~halts (TM_from_str "1RB1RC_0RC0LF_0RD1RG_1LE1RA_1LE0LF_1LC0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RF_0LD1LG_1RE1LA_1RE0RF_1RC0RF_---1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
