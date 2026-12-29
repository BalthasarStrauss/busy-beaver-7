(* SBC7_1926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1926_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1926_01 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LC_1RA1RC_1RG0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1926_02 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LC_1RA1RC_1RG0RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1926_03 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LC_1RA1RC_1RG1LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_1926_04 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LG_0RA0LC_1RC---_1RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_1926_05 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LG_0RA0LC_1RC---_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_1926_06 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LG_1LF0LC_1RC0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1926_07 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0LG_1RA0LC_1RG---_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1926_08 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0RC_1LF0LC_1RC1RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1926_09 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE0RC_1LF0LC_1RC1RG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1926_10 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE1LG_1RA0LC_1RG---_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_1926_11 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE1LG_1RA0LC_1RG---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_1926_12 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_0LE1RF_1LB1LE_0RC1LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_1926_13 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_1LE---_1LA0LD_0LC0RG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LA_1RE---_1RA0RD_0RC0LG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110110 d1=110111 d1a=11 *)
Lemma sbc7_1926_14 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0RA_1LE---_1LA0LD_0LC0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LF_1RD0LA_1RE---_1RA0RD_0RC0LG_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.
