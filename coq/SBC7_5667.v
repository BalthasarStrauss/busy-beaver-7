(* SBC7_5667.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5667) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5667_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD1LC_0RF1LE_0RA0LC_1LC1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5667_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LC0LF_1RA0RE_0RE1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5667_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LC0LF_1RA0RE_0RE1RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5667_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0RD_1RG0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5667_04 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0LE_1LC0LC_1RF0LE_1RG1RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5667_05 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0LE_1RE1LF_0RF0LG_1LG0LB_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RA0RE_1LE1RF_0LF0RG_1RG0RB_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_5667_06 : ~halts (TM_from_str "1RB0RD_1RC---_0LA0RA_0LE1RG_1LF0RE_1LC0LE_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RA0LA_0RE1LG_1RF0LE_1RC0RE_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5667_07 : ~halts (TM_from_str "1RB0RD_1RC---_0LC0LA_1RE1LF_0RF1RC_1LG1LB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0RC0RA_1LE1RF_0LF1LC_1RG1RB_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_5667_08 : ~halts (TM_from_str "1RB0RD_1RC---_0LD0LD_1RD1LE_1LC1RF_0RG0RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5667_09 : ~halts (TM_from_str "1RB0RD_1RC---_0LD0RE_1RE0RC_1RF1RA_1LG0LF_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5667_10 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1RA_1LE0RC_1RE1RF_1LD0LG_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5667_11 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1RD_1LE1LE_1RF0LC_1RA0RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5667_12 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5667_13 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5667_14 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
