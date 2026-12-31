(* BEC7_2679.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2679) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_00 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RE0LD_0LC0LA_0RB1RF_1RB0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_0LE0RD_0RC0RA_0LB1LF_1LB0LG_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2679_01 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_0LE1LG_1RF1LF_0RC1RA_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2679_02 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_0LE1LG_1RF1LF_0RC1RA_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=01 *)
Lemma bec7_2679_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RE0LD_0LC---_1LF0RB_1LA1LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LE0RD_0RC---_1RF0LB_1RA1RG_0RF1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A C [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2679_04 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RE0LD_0LC0RF_1RF0RG_1LB---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LE0RD_0RC0LF_1LF0LG_1RB---_1RA1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2679_07 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RE0LD_0LC1RG_1RF0RG_1LB---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LE0RD_0RC1LG_1LF0LG_1RB---_1RA1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2679_08 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RE0LD_0LC1RG_1RF0RG_1LG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LA_1LE0RD_0RC1LG_1LF0LG_1RG---_1RA1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2679_09 : ~halts (TM_from_str "1RB1LC_1LC0RB_0LE1LD_1LE0LF_1RF1LG_1RB0LB_---0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;1;0;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2679_10 : ~halts (TM_from_str "1RB1LC_1LC0RB_0RE0LD_1RA1LD_1RF1RC_1LG0LB_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2679_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_0LE0RF_0LA0LE_0RG0RF_1RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RD0LC_0LE0RF_1RA1LB_0LG1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LD0RC_0RE0LF_1LA1RB_0RG1LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2679_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RD0LC_0LE0RF_1RA1LB_1RA1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LD0RC_0RE0LF_1LA1RB_1LA1LG_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RD0LC_0LE0RF_1RA1LB_1RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LD0RC_0RE0LF_1LA1RB_1LB1LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_15 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RD0LC_0LE0RF_1RF1LB_1RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1LD0RC_0RE0LF_1LF1RB_1LB1LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2679_16 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_0LB1LG_1RA1LF_0RB0LA_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2679_17 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_0LB1LG_1RA1LF_0RB1LE_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_18 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA0LD_1LA1LG_1RF0RB_---0RG_0LA1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_19 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RD0LD_1LA1LG_1RF0RB_---0RG_0LA1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_20 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RD0LD_1LA1LG_1RF0RB_---1RB_0LA1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=011 *)
Lemma bec7_2679_23 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LA0LD_1LE0RF_0LF---_1RC0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_1RA0RD_1RE0LF_0RF---_1LC0RD_0LA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A E [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2679_24 : ~halts (TM_from_str "1RB1LC_1LC0RG_1LD0LB_1RE1LF_1RF0RE_0RA0RC_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
