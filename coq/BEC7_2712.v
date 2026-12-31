(* BEC7_2712.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2712) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2712_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RB1RE_1LA0LE_1RD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LG_1LB1LE_1RA0RE_1LD0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2712_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RB1RE_1LA0LE_1RD0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LG_1LB1LE_1RA0RE_1LD0LB_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2712_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD1RB_0RB1RE_1LA0LE_1RA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD1LB_0LB1LE_1RA0RE_1LA1LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2712_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_1LA0LE_0RB0LG_1RA0RB_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2712_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_1LA1RE_---0LA_1RD0RC_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_1RA1LE_---0RA_1LD0LC_0RA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2712_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_1RB1RE_1LA0LE_1RA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_1LB1LE_1RA0RE_1LA0LB_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2712_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_1RB1RE_1LA0LE_1RD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_1LB1LE_1RA0RE_1LD0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2712_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RG_1RB1RE_1LA0LE_1RD0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LG_1LB1LE_1RA0RE_1LD0LB_0RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2712_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RG_1RB1RE_1LA0LE_1RA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LG_1LB1LE_1RA0RE_1LA0LB_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2712_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RG_0LE0LD_1RE0RB_1RG1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LG_0RE0RD_1LE0LB_1LG1RA_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2712_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RF_1LA1LE_0RG0LC_0RE0RB_---0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2712_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD0LA_1LE1RC_0RG1LF_---1RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD0RA_1RE1LC_0LG1RF_---1LA_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2712_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1LF1LE_0LF0RB_1LC0LA_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=111 *)
Lemma bec7_2712_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1RF1LE_0LB1LE_---1RB_0RG1RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E C [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2712_20 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LA_1LE1RC_0RF0LA_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0RA_1RE1LC_0LF0RA_0LB1LF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2712_21 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0LA_1LE1RC_0RF1LD_0RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0RA_1RE1LC_0LF1RD_0LB1LF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D D [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2712_22 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RF_0RE0LD_1LF1LG_0LA1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LF_0LE0RD_1RF1RG_0RA1RB_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C D [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2712_23 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1RE_1RE0LD_1LA1RF_0LF0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD1LE_1LE0RD_1RA1LF_0RF0RG_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E D [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1000 *)
Lemma bec7_2712_24 : ~halts (TM_from_str "1RB1LD_1RC1LA_0LA0RC_1LG0LE_1LF1RG_1LC---_1LB0LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.
