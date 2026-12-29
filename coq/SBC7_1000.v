(* SBC7_1000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1000_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD0LF_0RB0RA_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1000_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1000_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1000_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1000_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RE_0RB0RA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1000_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RE_0RB0RA_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1000_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF1LE_0RE0LC_0RB0RA_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1000_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE0LD_0LA0LF_1LG0RA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE0RD_0RA0RF_1RG0LA_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1000_08 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE0LD_1LB0LF_1LG0RA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE0RD_1RB0RF_1RG0LA_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1000_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RG_1RA1LE_1RF0LE_0LD0RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1000_10 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LD_0RE1RF_1LF1RA_0LC0LG_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1000_11 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_0LC0RF_1LC1RE_1RB0RA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1000_12 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_0LC0RF_1LC1RE_1RB0RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1000_13 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_0LC0RF_1LC1RE_1RB0RA_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1000_14 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LE_0LE0RA_1LC0LF_1RG1LF_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
