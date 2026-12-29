(* SBC7_375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_00 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LC_1LF0LE_0LG0RB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_01 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LC_1LF1RF_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_02 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LE_1LF0LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_03 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LE_1LF0LE_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_04 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LE_1LF0LE_0LG0RB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_05 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LE_1LF1LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_06 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LE_1LF1RF_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_07 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RD_1LF0LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_08 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RD_1LF0LE_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_09 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RD_1LF0LE_0LG0RB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_10 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RF_1LF0LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_11 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RF_1LF0LE_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_12 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RF_1LF1LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_13 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE1RF_1LF1RF_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_375_14 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_1LC0LE_1LF0LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
