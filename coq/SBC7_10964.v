(* SBC7_10964.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10964) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10964_00 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0RG_0LF---_1RG0LC_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10964_01 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0RG_0LF---_1RG0LC_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10964_02 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0RG_0LF---_1RG0LC_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10964_03 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0RG_0LF1LG_1RG0LC_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10964_04 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0RG_0LF1RF_1RG0LC_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10964_05 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE0RG_0LF1RG_1RG1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10964_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RE_1LE1RF_0LF0RB_1RG0LC_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10964_07 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RG_1LE0RF_1RF0LC_0RA1LG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10964_08 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RG_1LE0RF_1RF0LC_0RA1LG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10964_09 : ~halts (TM_from_str "1RB1RC_0RC---_1LC1RD_0RF0LE_0LA1LE_0RG0RF_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10964_10 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0LE_0LA0RE_0RF0LC_1LE1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10964_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0LE_0LA0RE_0RF0LC_1RG1LB_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10964_12 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0LE_0LA0RE_0RF0LC_1RG1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10964_13 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RA_0LE1RD_0RB1RF_1LG0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LA_0RE1LD_0LB1LF_1RG0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10964_14 : ~halts (TM_from_str "1RB1RC_0RC---_1LD0RD_0LA1RE_0RC0LF_0LA1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD0LD_0RA1LE_0LC0RF_0RA1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
