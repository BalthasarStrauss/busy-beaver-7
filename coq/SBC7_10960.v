(* SBC7_10960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10960_00 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RF_1RF0LC_0RA1LG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10960_01 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RF_1RF0LC_0RA1LG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10960_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RF_1RF0LC_0RA1LG_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10960_03 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RF_1RF0LG_0RA1LE_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10960_04 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF---_1RG0LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10960_05 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF---_1RG0LC_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10960_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF---_1RG0LC_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10960_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF---_1RG0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10960_08 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10960_09 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1LE_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10960_10 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10960_11 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1LE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10960_12 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1LE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10960_13 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RC_1RG0LC_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10960_14 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1RC_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
