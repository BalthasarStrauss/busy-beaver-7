(* SBC7_10330.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10330) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10330_00 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1RE1RA_1RF0LA_0LA---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10330_01 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1RE1RA_1RF0LA_0LE---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10330_02 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RE0LD_0LA1RC_1LF0RD_0LA---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0LE0RD_0RA1LC_1RF0LD_0RA---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10330_03 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RF0LD_0LA1RE_0LB---_1LD0RD_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0LF0RD_0RA1LE_0RB---_1RD0LD_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10330_04 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RF0LD_0LA1RE_0RF---_1LD0RD_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0LF0RD_0RA1LE_0LF---_1RD0LD_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10330_05 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RF0LD_0LA1RE_0RF---_1LD0RD_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0LF0RD_0RA1LE_0LF---_1RD0LD_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10330_06 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RF0LD_0LA1RE_0RF---_1LD0RD_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0LF0RD_0RA1LE_0LF---_1RD0LD_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10330_07 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RF0LD_0LA1RE_0RF---_1LD0RD_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0LF0RD_0RA1LE_0LF---_1RD0LD_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10330_08 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LE1RD_1LE0RA_0LG0LF_---0LC_1RG0RD") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat G D A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10330_09 : ~halts (TM_from_str "1RB1LG_1LC---_0LA0LD_1RE1LD_1RF0RG_1RA0RE_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10330_10 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0LG0RE_1LE0RF_0RC0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0RG0LE_1RE0LF_0LC0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10330_11 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0LC_0LF0RC_0RB---_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0RC_0RF0LC_0LB---_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10330_12 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0LC_1LE0RF_0RC0LG_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0RC_1RE0LF_0LC0RG_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_10330_13 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0LC_1LE0RF_0RC0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0RC_1RE0LF_0LC0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10330_14 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0RE0LC_1LF0RC_0LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0LE0RC_1RF0LC_0RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
