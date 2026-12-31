(* BEC7_2556.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2556) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2556_00 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_1LE0LD_1LA1LG_1LF0RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD1LA_1RE0RD_1RA1RG_1RF0LB_---0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2556_02 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0LE_1LC0RA_1LF0LE_1RA1LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_1LD0RE_1RC0LA_1RF0RE_1LA1RC_---1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2556_03 : ~halts (TM_from_str "1RB0RD_1RC1LA_1RD0LE_1LE0RB_0RG0LF_1LC1LD_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2556_04 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LA0RC_0LE0LD_1RF---_1LB0LG_1LD0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2556_05 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LA0RC_0LE0LD_1RF---_1LB0LG_1LD1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2556_06 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LA0RC_0LE0LD_1RF---_1LB0LG_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2556_07 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LA0RC_1LD1LE_1LA---_1LB1RG_1RF0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2556_08 : ~halts (TM_from_str "1RB0RD_1RC1LF_0LA0RC_1LE1LD_1LA---_1LB1RG_1RF0LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2556_09 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD0RD_0RE0LG_1LF0LB_1LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_1LD0LD_0LE0RG_1RF0RB_1RB0LA_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E B [0] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [0] [1] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2556_10 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA0RC_0LE---_1LF0LA_1LB1LD_1LB1RE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2556_11 : ~halts (TM_from_str "1RB0RD_1RC1LG_0LA0RC_1LE---_1LF0LE_1LB0LD_1LB0RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_12 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LD_1LA0RE_1LF0LC_0LB0RG_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_13 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD0LD_1LA0RE_1LF0LC_0LB1LF_---1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_16 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_---1LE_1RC0LE_1LG1RA_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_---1RE_1LC0RE_1RG1LA_0LG0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_17 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_0RG1LE_1RC0LE_1LD1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_0LG1RE_1LC0RE_1RD1LA_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_18 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RG_---1LE_0LF0LE_0RB1RB_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LG_---1RE_0RF0RE_0LB1LB_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_19 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RG_---1LE_1RC0LF_1RC0LE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LG_---1RE_1LC0RF_1LC0RE_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_20 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RG_---1LE_1RC0LF_1RC0LF_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LG_---1RE_1LC0RF_1LC0RF_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2556_21 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RG_---1LE_1RF0LE_1LD0RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LG_---1RE_1LF0RE_1RD0LG_0LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2556_23 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LA0RC_0LG0LE_1LF---_1LG1LD_1LC1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2556_24 : ~halts (TM_from_str "1RB0RD_1RC1RC_1LD0RA_0RG0LE_0LF1LE_1RA1LF_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
