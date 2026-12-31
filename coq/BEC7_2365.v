(* BEC7_2365.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2365) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_00 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RA1RF_---1LD_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LA1LF_---1RD_0LE1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_01 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RB0RF_---1RD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LB0LF_---1LD_0LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_02 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RB0RF_---1RD_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LB0LF_---1LD_0LE1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_03 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RB0RF_0RG1LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LB0LF_0LG1RF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RB0RF_0RG1RE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LB0LF_0LG1LE_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_05 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RB1LF_---1RD_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LB1RF_---1LD_0LE1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_06 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RB1RF_---1LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LB1LF_---1RD_0LA1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_07 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE0RG_1RB1RF_---1LD_0RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE0LG_1LB1LF_---1RD_0LE1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE1LG_1RA0RF_0RA1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE1RG_1LA0LF_0LA1LE_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_09 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE1LG_1RA0RF_0RA1RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE1RG_1LA0LF_0LA1LE_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_10 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE1LG_1RB0RF_0RB1RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE1RG_1LB0LF_0LB1LE_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_11 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE1RG_0LB0RF_1RG1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE1LG_0RB0LF_1LG1LE_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_12 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD1LB_1RE1RG_1RB0RF_1RG1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD1RB_1LE1LG_1LB0LF_1LG1LE_---1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2365_13 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_---1LE_1LA1LF_1RF0RG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_---1RE_1RA1RF_1LF0LG_0LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2365_14 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_0LE0RD_1RC1LF_0LA1LG_0LC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2365_15 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LA0RB_0LC1RE_0RF---_1LA0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_0RA0LB_0RC1LE_0LF---_1RA0LG_1LF1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2365_17 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_---0RE_0RG1RF_1RG1RB_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_---0LE_0LG1LF_1LG1LB_1LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2365_18 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RA0RE_0RG0RF_1LA0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LA0LE_0LG0LF_1RA0RD_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2365_19 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RA0RE_0RG1RF_1LF1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LA0LE_0LG1LF_1RF1LB_---0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2365_21 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RG0RE_0RD0RF_1LA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LG0LE_0LD0LF_1RA0RD_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2365_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RG0RE_0RD1RF_1RD1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LG0LE_0LD1LF_1LD1LB_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_2365_24 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1LC_1RG0RE_0RD1RF_1RD1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA1RC_1LG0LE_0LD1LF_1LD1LB_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [1;1;1;1] [1;0;1;1] [1;1;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
