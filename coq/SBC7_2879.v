(* SBC7_2879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2879_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1RB1LE_0RF0LC_0RD0LC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2879_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1RB1LE_0RF0LC_1RB0LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_2879_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0LB_1LF0LG_1LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0RB_1RF0RG_1RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2879_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RA_1LA0LF_0LG---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LA_1RA0RF_0RG---_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2879_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RA_1LA0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LA_1RA0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2879_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RA_1LA0LF_0LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LA_1RA0RF_0RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2879_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RA_1LG0LF_0LD---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LA_1RG0RF_0RD---_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2879_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RA_1LG0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LA_1RG0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2879_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2879_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2879_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2879_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2879_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2879_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2879_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE0RB_1LA0LF_0LG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE0LB_1RA0RF_0RG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
