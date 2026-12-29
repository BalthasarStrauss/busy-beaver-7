(* SBC7_2669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_00 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1LB1LC_0LA0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1RB1RC_0RA0LC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_01 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1LB1LC_0LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1RB1RC_0RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_02 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1LB1LC_0LA0RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1RB1RC_0RA0LF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2669_03 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_04 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RB1LC_0LA0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RC_0RA0LC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_05 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RB1LC_0LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RC_0RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_06 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RB1LC_0LA0RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RC_0RA0LF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_07 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RB1LC_0LE0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RC_0RE0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_08 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RB1LC_0RB0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RC_0LB0RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_09 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RB1LC_0RC0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RC_0LC0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_10 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RB1LF_1LD0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LB1RF_1RD0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_11 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RF1LC_0LC0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LF1RC_0RC0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2669_12 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RF1LC_0RC0RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LF1RC_0LC0LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2669_13 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RG_1RF1LC_0RC0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LG_1LF1RC_0LC0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2669_14 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD0LB_0RE1LF_1LF1RA_0LA0LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
