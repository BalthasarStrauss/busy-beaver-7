(* BEC7_2663.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2663) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1000 *)
Lemma bec7_2663_00 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD1RD_1LA0LE_0LD1LF_0LC---_1RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A G [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=011 *)
Lemma bec7_2663_01 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RF0LD_0LE1LG_1LC---_1RB1RA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1LF0RD_0RE1RG_1RC---_1LB1LA_1RB0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F E [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=011 *)
Lemma bec7_2663_02 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RF0LD_0LE1LG_1LC---_1RB1RA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_1LF0RD_0RE1RG_1RC---_1LB1LA_1RE0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat F E [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2663_03 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LF1LD_1LE---_0RA0LF_1RG1LF_0RG0LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2663_04 : ~halts (TM_from_str "1RB1LB_1LC1LE_1LF1LD_1RA---_0RA0LF_1RG1LF_0RG0LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2663_06 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RF1LD_1LE---_0RA0LF_1RG1LF_0RG0LE") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2663_07 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RF1LD_1RA---_0RA0LF_1RG1LF_0RG0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F G [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2663_09 : ~halts (TM_from_str "1RB1LB_1LC1LF_0LA1LD_1LE0RD_1RF1LG_0LC1RC_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=001 *)
Lemma bec7_2663_11 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LG0RB_1RE0RA_0RF1LB_0LC---_1LD0LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C D [1] [1] [1;0;1] [0;0;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2663_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_0RD1LB_0RE1RD_1RF0LA_1RB0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_0LD1RB_0LE1LD_1LF0RA_1LB0LG_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B B [1] [1] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2663_13 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LC_1RA0RF_1RG1RF_0RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RC_1LA0LF_1LG1LF_0LD0RB_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2663_14 : ~halts (TM_from_str "1RB1LB_1LC1RF_---0LD_1LE0LA_1RA1LG_1RB0RF_1LE0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G F [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2663_15 : ~halts (TM_from_str "1RB1LB_1LC1RF_---0LD_1LE0LA_1RA1LG_1RB0RF_1LE0LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2663_16 : ~halts (TM_from_str "1RB1LB_1LC1RF_---0LD_1LE0LA_1RA1LG_1RB0RF_1LE0RD") c0.
Proof. solve_becpos7_vm 5000%N 6%nat G F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2663_17 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RD0LC_1LE0LF_1LC0RE_1RG1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_0LD0RC_1RE0RF_1RC0LE_1LG1LD_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1000 *)
Lemma bec7_2663_18 : ~halts (TM_from_str "1RB1LB_1LC1RF_0RD1LB_1RE1RD_0RF---_1RG0LA_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_0LD1RB_1LE1LD_0LF---_1LG0RA_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B B [1] [1] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2663_19 : ~halts (TM_from_str "1RB1LB_1LC1RG_---1RD_1RA1LE_1LD0LF_1LD0LA_1RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2663_20 : ~halts (TM_from_str "1RB1LB_1LC1RG_---1RD_1RG1LE_1LD0LF_1LD0LA_1RB0RG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2663_21 : ~halts (TM_from_str "1RB1LB_1LC1RG_0RE0LD_0RB1LA_1RF1RE_1LD0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LG_0LE0RD_0LB1RA_1LF1LE_1RD0LC_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E B [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=1110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=1110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=1110 *)
