(* SBC7_951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_951_00 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RG0LD_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_951_01 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RG0LD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_951_02 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RF_0LA0LD_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_951_03 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RF_0LA0LD_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_951_04 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_0LA0LD_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_951_05 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RB0LD_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_951_06 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RB0LD_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_951_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RB0LD_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_951_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RB0LD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_951_09 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RB0LD_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_951_10 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RB0LD_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_951_11 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RB0LD_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_951_12 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RG0LD_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_951_13 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1RB_1RG0LD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_951_14 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LE0LD_0LF0LF_1RA1LC_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.
