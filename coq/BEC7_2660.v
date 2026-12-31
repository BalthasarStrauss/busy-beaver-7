(* BEC7_2660.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2660) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2660_01 : ~halts (TM_from_str "1RB1LB_0RC1RE_1LD1RD_1RB1RG_1RF0LE_1LA1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LE_1RD1LD_1LB1LG_1LF0RE_1RA1LE_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2660_02 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD1RA_1RE0LD_1LA1RD_---1RG_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD1LA_1LE0RD_1RA1LD_---1LG_0LB1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2660_03 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LF_1LE0RC_0LF1LD_1LA---_0RG0LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B G [1] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2660_04 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LF_1LE0RC_1LF1LD_1LA---_0RG0LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat B G [1] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2660_05 : ~halts (TM_from_str "1RB1LB_1LA0LC_1LF1RD_0RE0LA_1LB1RE_---1LG_0LD0RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [1] [1;1] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2660_06 : ~halts (TM_from_str "1RB1LB_1LA1LC_---0LD_1LE0RB_1RF0LF_0LG0RF_0RE1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A F [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2660_07 : ~halts (TM_from_str "1RB1LB_1LA1LC_1RF0LD_1RE1LD_0RE0LC_0RG---_1LG1RB") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2660_08 : ~halts (TM_from_str "1RB1LB_1LA1RC_0LE1LD_1LE0RD_1RB1LF_1LC1LG_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2660_09 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LE1LD_0LE0RB_0LF1RE_0LG1LC_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2660_10 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LE1LD_0LE0RB_0LG1RF_---1RE_1RB1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2660_11 : ~halts (TM_from_str "1RB1LB_1LC---_1LE0LD_1LE0LA_1RF0RA_1RG0RF_1LC1RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C F [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2660_12 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RD0LB_1LA1RE_1RF0RG_1RD1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RB_0LD0RB_1RA1LE_1LF0LG_1LD1LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2660_13 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RD1RA_1LA1RE_1RF0RG_1RD1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RB_0LD1LA_1RA1LE_1LF0LG_1LD1LD_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2660_14 : ~halts (TM_from_str "1RB1LB_1LC0LB_1LF0RD_0LG0RE_1RC1RF_1RD1RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RB_1RF0LD_0RG0LE_1LC1LF_1LD1LA_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_15 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RG1LD_1LE0LD_0RF0LB_---0RA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LG1RD_1RE0RD_0LF0RB_---0LA_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2660_16 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LE0LD_1LE0LA_1RF0RA_1RB0RF_---1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C F [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_17 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_0RE0LG_0LF---_1RA0RA_0LE0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_18 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_0RE0LG_0LF---_1RA0RA_0LE0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_19 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_0LF0RE_0LG---_0RC0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_20 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_0LF0RE_0LG---_1RA0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_21 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_0LG0LF_1RA0RA_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_22 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_1LF0RE_0LG---_1RB0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_23 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_1LF0RE_1LG---_0RA0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2660_24 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA0LE_1LF0RE_1LG---_0RA0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
