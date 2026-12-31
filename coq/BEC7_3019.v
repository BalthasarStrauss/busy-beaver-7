(* BEC7_3019.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3019) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3019_00 : ~halts (TM_from_str "1RB1RF_1RC---_0LC0RD_1RE0RD_0LA1LG_0LE0LB_1LF1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=100 *)
Lemma bec7_3019_02 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LD_1LF1LE_0RE1LC_1RG0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0RD_1RF1RE_0LE1RC_1LG0RE_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [0] [0] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=100 *)
Lemma bec7_3019_03 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LD_1LF1LE_1LF1LC_1RG0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0RD_1RF1RE_1RF1RC_1LG0RE_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [0] [0] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=100 *)
Lemma bec7_3019_04 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LE_1LF1LE_0RC1LC_1RG0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0RE_1RF1RE_0LC1RC_1LG0RE_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [0] [0] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=100 *)
Lemma bec7_3019_05 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0LE_1LF1LE_0RE1LC_1RG0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0RE_1RF1RE_0LE1RC_1LG0RE_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [0] [0] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3019_07 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RD_1RE0RD_0LA1LG_0LE0LB_1LF1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=100 *)
Lemma bec7_3019_08 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RE_1LF1LE_0RC1LC_1RG0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LE_1RF1RE_0LC1RC_1LG0RE_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [0] [0] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=100 *)
Lemma bec7_3019_09 : ~halts (TM_from_str "1RB1RF_1RC---_0LD0RE_1LF1LE_0RE1LC_1RG0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RD0LE_1RF1RE_0LE1RC_1LG0RE_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [0] [0] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_3019_11 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LD_1LE0LE_1RA1LC_1RE0LG_1RF0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [1] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [1] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_3019_12 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LD_1LE0LE_1RA1LC_1RE1LG_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_3019_13 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0LD_1LE0LE_1RA1LC_1RE1LG_0RA0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_3019_15 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RG_0RE0LD_1LC1RA_0RG1LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LG_0LE0RD_1RC1LA_0LG1RD_0RA0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3019_16 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RG_0RE0LD_1LF1RA_1LC1RD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LG_0LE0RD_1RF1LA_1RC1LD_0RA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3019_17 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RG_1LE0LD_1RA1LD_0RC0RE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LG_1RE0RD_1LA1RD_0LC0LE_0RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_3019_18 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1LE0LD_1RA1LD_0RG0RE_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1RE0RD_1LA1RD_0LG0LE_1LD0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_3019_19 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RF0LE_0LG1LC_1LG0RF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LF0RE_0RG1RC_1RG0LF_0LA0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3019_20 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LC1LD_0RE0LG_0LA1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3019_21 : ~halts (TM_from_str "1RB1RF_1RC0LA_0LD0LF_1LF1RE_1RD---_0RG0LC_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RA_0RD0RF_1RF1LE_1LD---_0LG0RC_0LA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)
Lemma bec7_3019_22 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0RC_0RB0LE_0LC1LB_0LG1LE_---0LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;1;1;1] [1;1;1;1] [1;0;0;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3019_23 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD0RF_1RG1LE_1LB0RC_1RE0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD0LF_1LG1RE_1RB0LC_1LE0LG_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3019_24 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD1RC_1LE1RA_1LB0LD_0LE0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD1LC_1RE1LA_1RB0RD_0RE0LG_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
