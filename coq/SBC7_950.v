(* SBC7_950.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 950) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_950_00 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LC0LE_1LF---_1RG0LD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_950_01 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LE0LD_0LF0LG_0RA0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_950_02 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LE0LD_0LF0LG_0RA1RC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_950_03 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LE0LF_0RD0LB_1LG0RB_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_950_04 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LE0LF_0RD0LB_1LG1RB_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_950_05 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LE0LF_0RD0RB_1LG0RB_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_950_06 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RF_1LE0LF_0RD0RB_1LG1RB_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_950_07 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_950_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_950_09 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_950_10 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_950_11 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_950_12 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_950_13 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_950_14 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RB0LD_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.
