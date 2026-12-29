(* SBC7_5604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5604_00 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD0LC_1RE0LA_0RF---_1RG---_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD0RC_1LE0RA_0LF---_1LG---_0LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5604_01 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD0LC_1RE0LA_0RF---_1RG0RD_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD0RC_1LE0RA_0LF---_1LG0LD_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5604_02 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD0LC_1RE0LA_0RF---_1RG1RD_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD0RC_1LE0RA_0LF---_1LG1LD_0LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5604_03 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD0LC_1RE0LA_0RF0RD_1RG---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD0RC_1LE0RA_0LF0LD_1LG---_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5604_04 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD0LC_1RE0LA_0RF1RD_1RG---_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD0RC_1LE0RA_0LF1LD_1LG---_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5604_05 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LF1RD_---0LE_0RF0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_0RF1LD_---0RE_0LF0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_5604_06 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RA0LB_1RA0LA_1LD1RF_1RG---_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5604_07 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LA0RD_0RG0LB_0RC1RF_0RG---_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5604_08 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LE1RD_0RC1LE_0LF0RA_1RD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_1RE1LD_0LC1RE_0RF0LA_1LD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5604_09 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LE1RD_0RC1RE_0LF---_1LD1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_1RE1LD_0LC1LE_0RF---_1RD1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5604_10 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LE1RD_0RC1RE_0LF---_1RD1LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_1RE1LD_0LC1LE_0RF---_1LD1RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5604_11 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1LA---_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5604_12 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RE1LG_1LC0RF_1RD0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5604_13 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RE1LG_1LC0RF_1RD0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5604_14 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RE1LG_1LC0RF_1RD1RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
