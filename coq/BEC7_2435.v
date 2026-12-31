(* BEC7_2435.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2435) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1111 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2435_01 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RF0LD_0LE1LA_0LC---_1LG1RG_1LC0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2435_02 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD0RD_1RE0LD_1RF---_0RB1RA_1LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_1RD0LD_1LE0RD_1LF---_0LB1LA_1RG0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F D [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2435_03 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RD1LD_1LE0RF_1LB0LC_0LE1RC_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2435_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RE0LD_1LB1RF_1RA0RF_0LC1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LE0RD_1RB1LF_1LA0LF_0RC1LG_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2435_05 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RF0LD_0LE0LC_0RB---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LF0RD_0RE0RC_0LB---_1RG1LF_1RB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2435_06 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RF0LD_0LE0LC_1RC---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LF0RD_0RE0RC_1LC---_1RG1LF_1RB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2435_07 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RF0LD_1LE0LC_0RF---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LF0RD_1RE0RC_0LF---_1RG1LF_1RB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2435_08 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RF0LD_1LE0LC_1LB---_1LE0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LF0RD_1RE0RC_1RB---_1RE0LG_1LA1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2435_09 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RF0LD_1LE0LC_1RF---_1LG1RF_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_0LF0RD_1RE0RC_1LF---_1RG1LF_1RB0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2435_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LC_0RE1LB_0RG1RF_1LD0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RC_0LE1RB_0LG1LF_1RD0LE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2435_11 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD1LC_1RE1LG_0RE1RA_0LD1LA_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2435_12 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0LD_1LB0LC_1RB0RF_0RB0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0RD_1RB0RC_1LB0LF_0LB0LG_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2435_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0LD_1LB0LC_1RB0RG_0RE0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0RD_1RB0RC_1LB0LG_0LE0LF_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2435_15 : ~halts (TM_from_str "1RB0LF_1LC1RC_---1RD_0LF0RE_1LE1LA_1RG1LF_0RG0LA") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2435_16 : ~halts (TM_from_str "1RB0LF_1LC1RC_1RE1LD_0LB0RD_---0RA_1LG0LF_1RB1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F D [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2435_17 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LD_1RE1RG_0RG1LF_1RG0LF_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RD_1LE1LG_0LG1RF_1LG0RF_0LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A F [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2435_18 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1RD_1LA0RE_0RD1RB_1LE0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_---1LD_1RA0LE_0LD1LB_1RE0RG_0RA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2435_19 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LC0LD_1LE1RB_1RA0RG_1RE1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_0RC0RD_1RE1LB_1LA0LG_1LE1LF_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=001 *)
Lemma bec7_2435_20 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE0RD_1LA0RC_1RC---_1LD1LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE0LD_1RA0LC_1LC---_1RD1RG_0RB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [0] [1] [0;0;0] [0;0;1] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0] [1] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2435_21 : ~halts (TM_from_str "1RB0LF_1LC1RD_1RB1LA_1RE0RB_1RF---_0LA1LG_1LF1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G B [1] [0] [1;0;1;1] [1;1;1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;1] [1;1;1;1] [0;1;1;1] (@nil Sym) [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2435_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RE0RE_0LB0RD_1LE1LG_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2435_24 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LD_0RD1RE_1LA0RE_1LG0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RD_0LD1LE_1RA0LE_1RG0RA_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
