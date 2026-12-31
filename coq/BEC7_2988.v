(* BEC7_2988.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2988) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2988_00 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LC0LD_1LE1RF_1RA0RG_1LC1RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_0RC0RD_1RE1LF_1LA0LG_1RC1LD_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat F C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2988_02 : ~halts (TM_from_str "1RB1RE_1LC1LE_0RE0LD_0LB0LC_1LD1RF_1RC0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RE_0LE0RD_0RB0RC_1RD1LF_1LC0LG_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A B [0] [0] [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2988_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LA0RD_0RG1RC_1RF0LB_1LB1RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_0RA0LD_0LG1LC_1LF0RB_1RB1LE_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F F [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] F F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2988_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_0LD0LB_1RE---_1LE0RA_1RG0LF_1LB1RA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F E [0] [1] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2988_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD0LB_0RA---_1LE0RA_1RG0LF_1LB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F E [0] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=0101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2988_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1LB_0RE1RD_1RB0LG_1RA0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LD1RB_0LE1LD_1LB0RG_1LA0LA_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2988_08 : ~halts (TM_from_str "1RB1RE_1LC1LG_0LD0LC_1RE1LC_0RF---_1RA0RE_0RG0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2988_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB1LD_1LE1RF_0RF0RG_---0LC_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB1RD_1RE1LF_0LF0LG_---0RC_0LB0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2988_13 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_1LA1LG_0RF1RF_---0RA_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_1RA1RG_0LF1LF_---0LA_0LC1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2988_14 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD0LC_1LE---_1RF0LG_1LA1LF_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD0RC_1RE---_1LF0RG_1RA1RF_0LB0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2988_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LE0RD_1RA1LB_0LF0LD_1RC0LG_---0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D B [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0011 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2988_18 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RA0LD_0LE1LB_1RF1RG_1RC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_0LA0RD_0RE1RB_1LF1LG_1LC0LA_0LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2988_20 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LD_0RA0LG_1LF0RE_1RA0LF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_---1RD_0LA0RG_1RF0LE_1LA0RF_0LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=01 *)
Lemma bec7_2988_21 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE0RF_1RA0RG_0LA1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE0LF_1LA0LG_0RA1RA_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;0] [0;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2988_22 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1RB_1RA0RF_---0RG_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LB_1LA0LF_---0LG_1RC1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat G C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2988_23 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1RB_1RA0RF_---1LG_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LB_1LA0LF_---1RG_0LG0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2988_24 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1RB_1RA0RF_0RG0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1LB_1LA0LF_0LG0RF_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
