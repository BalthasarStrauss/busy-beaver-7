(* BEC7_2889.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2889) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2889_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA0LD_1LE---_0RF0LF_0LC1LC_1RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2889_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA1LD_1RE---_1LA0LF_0LC1LE_1RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F G [1] [0] [0;0;0] [1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2889_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE0LD_0LC0RE_1RF---_1LA0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE0RD_0RC0LE_1LF---_1RA0RD_1LB1RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=011 *)
Lemma bec7_2889_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RF0LD_1LE0RC_0LC---_1LA0LD_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LF0RD_1RE0LC_0RC---_1RA0RD_0LA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A E [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2889_05 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RD0LB_0LG1RE_1LC0RE_1LB1LD_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2889_06 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0RC_1LE1RC_0LF1LD_1LG0LF_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2889_07 : ~halts (TM_from_str "1RB1LF_1LC1LD_0RC0RD_1RF1LE_1RC1LD_1LA0LG_---0LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=100 *)
Lemma bec7_2889_08 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LA0LB_0LA0RE_1RB1RE_0LC0LG_0RD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B B [0] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2889_11 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LF1RB_---0LE_1LC1LB_0LG0RF_1RG1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2889_12 : ~halts (TM_from_str "1RB1LF_1LC1LE_---1LD_1LA0LD_0RF0RA_0RB1RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_---1RD_1RA0RD_0LF0LA_0LB1LG_1LE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2889_13 : ~halts (TM_from_str "1RB1LF_1LC1LE_---1LD_1LA0LD_0RF0RB_0RB1RG_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_---1RD_1RA0RD_0LF0LB_0LB1LG_1LE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2889_14 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RE1LD_1LA0LD_---0RF_0RG1RG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_1LE1RD_1RA0RD_---0LF_0LG1LG_0LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2889_15 : ~halts (TM_from_str "1RB1LF_1LC1LF_1RF0LD_0RE0LB_1LB1RA_0RG0RE_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D A [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=01 *)
Lemma bec7_2889_16 : ~halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1LA1LE_1LD1RC_0LB0RG_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_---0RD_1RA1RE_1RD1LC_0RB0LG_0LG1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A E [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2889_17 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LB0LD_0RE0LG_1RF1LG_---0RB_1LE0LE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2889_18 : ~halts (TM_from_str "1RB1LF_1LC1RA_0LD0LC_0LE0RF_1RE1LF_0RB0RG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0RD0RC_0RE0LF_1LE1RF_0LB0LG_---1LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2889_19 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_---0RF_1RB0RG_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_---0LF_1LB0LG_1LD1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2889_20 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_0RG1RF_0RB0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_0LG1LF_0LB0LB_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2889_21 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RB0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LB0LA_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2889_22 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LC_1LB1RE_1RG1RF_0RB0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RC_1RB1LE_1LG1LF_0LB0LB_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2889_23 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LD_0LE0RD_1LA---_0LG0RG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RD_0RE0LD_1RA---_0RG0LG_1RB0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2889_24 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RD0LD_0LE0RD_1LA0RC_0LG0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LA_0LD0RD_0RE0LD_1RA0LC_0RG0LE_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A A [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.
