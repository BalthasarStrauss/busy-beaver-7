(* BEC7_2967.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2967) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2967_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF0LD_0RE0LC_1RA0RB_1LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LF0RD_0LE0RC_1LA0LB_1RG---_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2967_01 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF0LD_0RE0LC_1RA0RC_1LC---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LF0RD_0LE0RC_1LA0LC_1RC---_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2967_02 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF0LD_0RE0LC_1RA0RC_1LC---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LF0RD_0LE0RC_1LA0LC_1RC---_0RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2967_03 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF0LD_0RE0LC_1RA0RC_1LC---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LF0RD_0LE0RC_1LA0LC_1RC---_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2967_04 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF0LD_0RE0LC_1RA0RC_1LG---_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1LF0RD_0LE0RC_1LA0LC_1RG---_0RE0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=11 *)
Lemma bec7_2967_05 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_1RE0RA_0RA1RF_0RG0RE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_1LE0LA_0LA1LF_0LG0LE_---1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A C [0] [1] [0;1] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] (@nil Sym) [0] [1] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2967_08 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA1LD_0RE0RF_1RG1RC_0RB0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1LA1RD_0LE0LF_1LG1LC_0LB0RG_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D D [1] [1] [1;1;0] [1;0;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2967_09 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LE1RA_1RE0RD_0LF1LE_1RG1LB_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=111 *)
Lemma bec7_2967_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LD0LC_0RA1LB_0RF1RE_1RC0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_1RD0RC_0LA1RB_0LF1LE_1LC0LG_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2967_11 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD0LC_0LE0RF_1RE1LF_0RB0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD0RC_0RE0LF_1LE1RF_0LB0LG_---1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2967_12 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LD0LC_0LE0RG_1RE1LF_0RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0RD0RC_0RE0LG_1LE1RF_0LB0LA_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2967_13 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RE1LA_0RC1LG_0RF0LD_1RA---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_0LE1RA_0LC1RG_0LF0RD_1LA---_1RD1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A G [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2967_16 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LF0RA_1LE0RG_0RB1RE_1RE0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1RF0LA_1RE0LG_0LB1LE_1LE0RF_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2967_17 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LF1LA_1RE0RG_0RB0LA_1RE0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LA_1RF1RA_1LE0LG_0LB0RA_1LE0RF_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2967_18 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD1RA_1LE0LG_0RC1LF_1RD0LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD1LA_1RE0RG_0LC1RF_1LD0RF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2967_19 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RG1RA_1LE0RC_---1LF_1RD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LG1LA_1RE0LC_---1RF_1LD0RF_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2967_20 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RG1RA_1LE0RC_0RC1LF_1RD0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LG1LA_1RE0LC_0LC1RF_1LD0RF_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2967_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RG1RA_1LE0RC_0RD1LF_1RD0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LG1LA_1RE0LC_0LD1RF_1LD0RF_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2967_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RG1RA_1LE0RC_---1LF_1RD0LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1LG1LA_1RE0LC_---1RF_1LD0RF_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2967_23 : ~halts (TM_from_str "1RB1RD_1LC1RC_1RB0LD_0RE0LC_1RA0RF_0LG1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LC_1LB0RD_0LE0RC_1LA0LF_0RG1LG_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2967_24 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LC0LD_1LE1RB_1RF0RG_1LA1RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LD_0RC0RD_1RE1LB_1LF0LG_1RA1LE_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
