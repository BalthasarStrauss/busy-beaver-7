(* SBC7_5553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_00 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RB_0LE1LG_1RG1LF_0LB0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LB_0RE1RG_1LG1RF_0RB0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_01 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RB_0LE1LG_1RG1LF_1RE0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LB_0RE1RG_1LG1RF_1LE0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5553_02 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RB_0LE1RG_1RG1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LB_0RE1LG_1LG1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_03 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RC_0LE1RF_1RB0LB_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_04 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RF_0LE---_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_05 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RF_0LE---_1RB0LB_1LC0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5553_06 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RF_0LE1RA_1RB0LB_0RG---_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5553_07 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RF_0LE1RB_1RC0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_08 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RG_0LE---_0RG1LF_0LB0RA_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LG_0RE---_0LG1RF_0RB0LA_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_09 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_10 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_11 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_12 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RC_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LC_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_13 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5553_14 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RA_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LA_0LC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
