(* BEC7_2669.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2669) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2669_00 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LB_---0LE_0LF0RF_1RG0RA_1RA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2669_01 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD1LB_---0RE_0LF1RG_1RA0LE_0RD0RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;1;0] [0;1;1] [1;0;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2669_02 : ~halts (TM_from_str "1RB1LC_0LA1RC_1LD0RF_1RE---_1LG0LF_0RC1LE_1RB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2669_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB0LC_1RE0RG_1RF1RF_1LA1RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB0RC_1LE0LG_1LF1LF_1RA1LD_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2669_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RD0RE_1RB1RG_1RB0LC_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2669_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA1RE_---0RE_1RF0LA_1RC0RG_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA1LE_---0LE_1LF0RA_1LC0LG_0LC0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C C [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2669_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA1RF_1LE0RC_0RF0RE_1RC0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA1LF_1RE0LC_0LF0LE_1LC0RG_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2669_07 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LC_1RA0LE_0LF1LG_---0RC_1LD0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2669_08 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LC_1RA0LE_0LF1LG_---1RA_1LD0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2669_09 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LC_1RA0LG_1RB1LF_1LD0RB_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2669_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LG_1LA1LA_0LA0RF_1RE0RF_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2669_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LG_1LA1LA_1RF0RE_0LA0RE_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C E [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2669_13 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD1LE_0RA1RE_1LB0LC_---1RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD1RE_0LA1LE_1RB0RC_---1LG_0LE0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A B [0] [1] [1;1;0;1] [1;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) [0] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2669_14 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD1LE_0RA1RE_1LB0LC_---1RG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD1RE_0LA1LE_1RB0RC_---1LG_0LE1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A B [0] [1] [1;1;0;1] [1;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) [0] [1] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1001 *)
Lemma bec7_2669_15 : ~halts (TM_from_str "1RB1LC_0LA1RF_0RD1LE_0RA1RE_1LB0LC_---1RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_0LD1RE_0LA1LE_1RB0RC_---1LG_0LE1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A B [0] [1] [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2669_16 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD---_1LE1LE_1RB1LG_0LG0RF_0RA0LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2669_17 : ~halts (TM_from_str "1RB1LC_0LA1RG_1LD---_0LE0LD_1LF1LE_1RB0RA_0RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10 *)
Lemma bec7_2669_18 : ~halts (TM_from_str "1RB1LC_0LB1LA_1RD0LD_1RE1RB_1RF---_0RG0RC_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RB1RA_1LD0RD_1LE1LB_1LF---_0LG0LC_1RB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat G B [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2669_19 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1RD_0RC0RD_1LF0RB_1LG1LE_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat F D [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_2669_20 : ~halts (TM_from_str "1RB1LC_0LC---_0LE1RD_0RC0RD_1LF0RB_1RG1LE_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E D [1] [0] [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2669_21 : ~halts (TM_from_str "1RB1LC_0LC---_0RC0LD_1RE0LE_1LF0RE_0LG1LF_1RD1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2669_22 : ~halts (TM_from_str "1RB1LC_0LC---_1RD0LC_0RE0RA_1LF1RF_1LC1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1LD0RC_0LE0LA_1RF1LF_1RC1LG_1LD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2669_23 : ~halts (TM_from_str "1RB1LC_0LC---_1RE1LD_1LC0LD_1RF0RE_1RG0LA_1LD0RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2669_24 : ~halts (TM_from_str "1RB1LC_0LC0LA_0RD0LC_1LA1RE_1RF0RG_1RD1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0RA_0LD0RC_1RA1LE_1LF0LG_1LD1LD_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat E C [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
