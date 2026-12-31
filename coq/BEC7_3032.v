(* BEC7_3032.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3032) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_00 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_---0LF_1RB0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_---0RF_1LB0RF_1RB0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_01 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_---0LF_1RB0LF_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_---0RF_1LB0RF_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_02 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_0RF0LE_0LA---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_0LF0RE_0RA---_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_03 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_0RF0LE_0LA---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_0LF0RE_0RA---_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_04 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_0RF0LE_0LA---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_0LF0RE_0RA---_1LB0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_05 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_0RF0LE_0LG---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_0LF0RE_0RG---_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_06 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_1RF0LE_0RC---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_1LF0RE_0LC---_0RC0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_07 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_1RF0LE_0RC---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_1LF0RE_0LC---_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_08 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RA_1RF0LE_0RC---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LA_1LF0RE_0LC---_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_09 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RF_---0LF_1RB0LF_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LF_---0RF_1LB0RF_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_10 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RA_1LE0RF_---0LF_1RB0LF_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LA_1RE0LF_---0RF_1LB0RF_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_11 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RF_1LE---_0LG0LA_0LF1RA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LF_1RE---_0RG0RA_0RF1LA_0RE0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_12 : ~halts (TM_from_str "1RB1RG_0RC0LC_1LD1RF_1LE---_0LG0LA_1RB1RA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RC_1RD1LF_1RE---_0RG0RA_1LB1LA_0RE0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3032_13 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RA_1LE1RF_0RF0LE_1LD1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD0LA_1RE1LF_0LF0RE_1RD1LB_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_14 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RD_1LE1RA_0LG0LF_1RB0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LD_1RE1LA_0RG0RF_1LB0RF_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3032_15 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD1RD_1LE1RF_1RB0LE_1RB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD1LD_1RE1LF_1LB0RE_1LB0LA_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3032_16 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_3032_17 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD1LF_1LE1RD_0LF1RC_1RA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_0LD1RF_1RE1LD_0RF1LC_1LA0RE_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3032_19 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LB1RD_0LB1RE_0RF1RD_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RB1LD_0RB1LE_0LF1LD_1RC0LA_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3032_20 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_1LE1RB_0RF1LD_0LD1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_1RE1LB_0LF1RD_0RD1LF_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3032_21 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RA_1LE1RB_0RF1LD_0RC1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LA_1RE1LB_0LF1RD_0LC1LF_0RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F D [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_3032_22 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD0RD_1LB1LF_0LB---_0RA1LF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD0LD_1RB1RF_0RB---_0LA1RF_1LD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3032_24 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RA_1LB1RF_1LB0LF_1LE1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0LA_1RB1LF_1RB0RF_1RE1LD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [1;0] [1;1] [1;1] (@nil Sym) 15000%N. Qed.
