(* BEC7_2530.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2530) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2530_00 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0RD_1LE1RE_1RC0LG_1RD0RA_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0LD_1RE1LE_1LC0RG_1LD0LA_0LC1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_01 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LD0RD_1RE0LD_0RF0LG_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1RD0LD_1LE0RD_0LF0RG_1RC1LG_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2530_02 : ~halts (TM_from_str "1RB0RC_1LC0LB_0LE1RD_0LB0RE_0RF0RG_1RD1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_0RE1LD_0RB0LE_0LF0LG_1LD1LA_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2530_03 : ~halts (TM_from_str "1RB0RC_1LC0LB_0LE1RD_0LB0RE_0RF1RG_1RD1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RB_0RE1LD_0RB0LE_0LF1LG_1LD1LA_1RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [1] [0] [1;1;0;0] [0;1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) [1] [0] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2530_04 : ~halts (TM_from_str "1RB0RC_1LC0LD_0LE1LD_0LB0RF_1LA0LF_1RG---_0RG0RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B B [0] [1] [0;0;1;0] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [0;0;0;1] [1;0;1;0] (@nil Sym) [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2530_05 : ~halts (TM_from_str "1RB0RC_1LC0LD_0RD0LC_1LE1RF_0LB---_1RG1LE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_0LD0RC_1RE1LF_0RB---_1LG1RE_1LA0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_1LD0RD_0RB0LE_1RD0LE_0RG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1RD0LD_0LB0RE_1LD0RE_0LG1LA_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_08 : ~halts (TM_from_str "1RB0RC_1LC0LF_1LD0RD_1RE0LD_0RB0LF_0RG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1RD0LD_1LE0RD_0LB0RF_0LG1LA_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_1LD0RD_1RE0LD_0RB1RB_0RG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1RD0LD_1LE0RD_0LB1LB_0LG1LA_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2530_10 : ~halts (TM_from_str "1RB0RC_1LC0LF_1LF1RD_0LF0RE_0RD0RG_0RC0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1RF1LD_0RF0LE_0LD0LG_0LC0RB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B B [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_2530_11 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0RA_0RB0RE_1LF1RC_1LG---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0LA_0LB0LE_1RF1LC_1RG---_0RD0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [0] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [0] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_12 : ~halts (TM_from_str "1RB0RC_1LC0LG_---0RD_1RE0LD_0RF0LG_1LG1RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_---0LD_1LE0RD_0LF0RG_1RG1LG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_13 : ~halts (TM_from_str "1RB0RC_1LC0LG_---0RD_1RE0LD_0RF1RB_1LG1RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_---0LD_1LE0RD_0LF1LB_1RG1LG_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_15 : ~halts (TM_from_str "1RB0RC_1LC0LG_1LD0RD_1RE0LD_0RF1RB_1LC1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_1RD0LD_1LE0RD_0LF1LB_1RC1LG_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2530_17 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RA1RD_0RG1LE_1LB0LF_0LE---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LA1LD_0LG1RE_1RB0RF_0RE---_1LG0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2530_18 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LC0LA_0RF0RG_1RA---_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_0RC0RA_0LF0LG_1LA---_0RF1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2530_20 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE---_1LA0RF_1LG1LB_1RA0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2530_21 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0LG_1LA0RF_1LD1LB_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2530_23 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LF1LD_1LE0RA_1LC0LG_1RA1LA_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2530_24 : ~halts (TM_from_str "1RB0RC_1LC0RC_1LG0LD_1RE0RF_1RF0LB_0LE0RD_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
