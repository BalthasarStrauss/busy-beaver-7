(* SBC7_2880.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2880) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2880_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2880_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LG0LF_0LD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RG0RF_0RD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2880_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LG0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RG0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2880_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RC_1LF0LG_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LC_1RF0RG_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2880_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RE_1LF0LG_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LE_1RF0RG_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2880_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LA_1LG0LF_0LD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RA_1RG0RF_0RD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2880_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LB_1LG0LF_0LD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RB_1RG0RF_0RD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2880_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_0RD0LF_0LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_0LD0RF_0RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2880_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_0RD0LF_0LG---_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_0LD0RF_0RG---_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2880_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_0RD0LF_0LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_0LD0RF_0RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2880_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_0RD0LF_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_0LD0RF_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2880_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LC_0RD0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RC_0LD0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2880_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LE_1LF0LG_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RE_1RF0RG_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2880_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF0LE_0LD---_1LG0LE_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RF0RE_0RD---_1RG0RE_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2880_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LF0LE_0LD---_1LG0LE_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RF0RE_0RD---_1RG0RE_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.
