(* BEC7_2379.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2379) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_00 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RB_1RB1RD_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LB_1LB1LD_0RE0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_01 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RB_1RB1RD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LB_1LB1LD_0RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_02 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RB_1RB1RD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LB_1LB1LD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_03 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RB_1RB1RD_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LB_1LB1LD_0RE1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_04 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RC_0LG1RD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LC_0RG1LD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RC_1RB1RD_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LC_1LB1LD_0RE0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_06 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RC_1RB1RD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LC_1LB1LD_0RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RC_1RB1RD_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LC_1LB1LD_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_---0LD_0RE0LA_1RF0RC_1RB1RD_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_---0RD_0LE0RA_1LF0LC_1LB1LD_0RE1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2379_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF0RA_0RE---_1LF1RG_1LA0LG_1RE0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2379_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RD1RC_1LE1RA_1LE0LF_1RC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LD1LC_1RE1LA_1RE0RF_1LC0RF_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2379_12 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RB1LD_0RE0LD_0LB1RF_1RA0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LB1RD_0LE0RD_0RB1LF_1LA0LD_1RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2379_13 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RB1LD_0RE0LD_0LB1RF_1RA0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1LB1RD_0LE0RD_0RB1LF_1LA0LD_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [1;1;1;0] (@nil Sym) [0] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2379_17 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LB1RC_1RE1LD_0RF0LA_0RE1LG_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2379_18 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1RA_---0LE_1LB1RF_1LG0RF_1LC1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2379_19 : ~halts (TM_from_str "1RB0LD_1LC1LG_0LD0LB_1RE1LA_1RF0RE_1LC0RC_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2379_20 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RD0LB_1RE1LA_1RF0RE_0LG0RC_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2379_22 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LE1LA_0LF0RE_1RF---_1RB1RG_0LG1LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F F [0] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [0] [1] F F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2379_23 : ~halts (TM_from_str "1RB0LD_1LC1RA_0RD0LC_1LB1RE_1LF1RF_1RG0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_0LD0RC_1RB1LE_1RF1LF_1LG0LB_---1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2379_24 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1LC_0LE1LA_1RF1LG_0RF1RA_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
