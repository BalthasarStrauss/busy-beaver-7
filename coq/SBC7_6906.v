(* SBC7_6906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6906_00 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LF0RA_1LC0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6906_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LF0RA_1LC0LF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6906_02 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LG_0RE0RA_1LF1RA_0LC---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6906_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LG_0RE0RD_1LF1RA_0LC---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6906_04 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD1LF_0RE0RD_1LF1RA_0LC1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6906_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD1RA_1LE0RF_0RE1LB_---0LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=110 d1a=- *)
Lemma sbc7_6906_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD1RA_1LE0RF_0RG1LB_---0LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6906_07 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD1RA_1LE0RF_1RC1LB_---0LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6906_08 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD---_0LE1LD_1RF1LD_0RA0RF_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6906_09 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD---_1LF0LE_1RG1LD_1RF1RA_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6906_10 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD---_1RF1LE_0LD1LC_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6906_11 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD---_1RF1LE_0LD1LE_0RA0RF_1LD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6906_12 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD1RA_1LE0RC_1RC1LF_1RD0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6906_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD---_1LE1RF_0LB0LC_0RA0LB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6906_14 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD---_1LE1RF_0LB0LC_0RA0LD_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
