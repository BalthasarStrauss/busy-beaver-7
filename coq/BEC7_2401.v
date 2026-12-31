(* BEC7_2401.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2401) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2401_00 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LC1LF_1RC0LG_---1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2401_01 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LA0RD_0LC1LF_1RC0LG_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2401_02 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1RB0RD_0LF1RC_0LG---_0RC0LC") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2401_03 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LD0RC_1LA1LG_0LD0RF_0RB---_1RC0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2401_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1RD_1LC0RD_0RA1LF_0RG1RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1RA1LD_1RC0LD_0LA1RF_0LG1LA_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [1] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2401_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE0RD_1LB0RB_1LA0LG_1LC1RA_---0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2401_09 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE0RD_1LB0RB_1LA1LG_1LC1RA_---0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2401_10 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LE0RD_1LB0RB_1LA1LG_1LC1RA_---1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2401_12 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE1LD_0LC0LA_1LF0LA_1RB---_0RG0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E G [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2401_13 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RE0LD_1RC0RD_0LF0RB_1LA1LF_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2401_14 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RE1LD_1RE0RG_0LF0RB_1LA1LF_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F C [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2401_15 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RE_1LA1RG_0RF0LA_1RC0RA_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LE_1RA1LG_0LF0RA_1LC0LA_1LD1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2401_16 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RE_1LA1RG_0RF0LA_1RC0RD_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0RD1LE_1RA1LG_0LF0RA_1LC0LD_1LD1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2401_17 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RA_1LE0RA_1RF0LG_0RG1LA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LA_1RE0LA_1LF0RG_0LG1RA_1LD0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G G [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] G G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2401_18 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RA_1LE0RA_1RF0LG_0RG1LF_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LA_1RE0LA_1LF0RG_0LG1RF_1LD0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2401_19 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RA_1LE0RA_1RF0LG_0RG1LG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LA_1RE0LA_1LF0RG_0LG1RG_1LD0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G G [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=010 *)
Lemma bec7_2401_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_1LF0LD_0LC0LB_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD1LG_0RA0LB_1RF0RD_0RC0RB_0LD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [0] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;0;1] [0;1] [0] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2401_21 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LC_1LA0LA_1RF1LC_0RF1RG_1LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [0;1] [0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2401_22 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0LA0LE_1LE1RF_0RD1LG_0LF0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2401_24 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_1LE0RE_1RF1LC_1LA0RG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LG_1RE0LE_1LF1RC_1RA0LG_1LB0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
