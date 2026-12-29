(* SBC7_2878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RC_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LC_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RC_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LC_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2878_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RC_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LC_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LC_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1LC1LE_1LB---_0LG0RF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RF_1RC1RE_1RB---_0RG0LF_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2878_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1RB1LE_0RE0LC_---1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2878_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_1RB1LE_0RE0LC_---1RG_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2878_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_0RE0RA_1LD0LF_1LC---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_0LE0LA_1RD0RF_1RC---_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LC1LE_0LF---_0RC0LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RC1RE_0RF---_0LC0RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LC1LE_0LF---_0RC0LD_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RC1RE_0RF---_0LC0RD_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2878_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LC1LE_0LF---_0RC0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RC1RE_0RF---_0LC0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2878_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LC1LE_1LF---_1RC0LD_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RC1RE_1RF---_1LC0RD_0RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2878_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1LE0RA_1LA0LF_1LG---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RG_1RE0LA_1RA0RF_1RG---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2878_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LG_1RB1LE_0RE0LF_1LA---_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
