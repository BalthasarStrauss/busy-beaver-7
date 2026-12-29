(* SBC7_688.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 688) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_0RF0LD_1RG0LE_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_0RF0LD_1RG1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_0RF0LD_1RG1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_0RF1LE_1RG0LB_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_688_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LB_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_688_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LB_1RG0LB_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_688_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LD_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_688_07 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LD_1RG0LB_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_688_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LD_1RG0LD_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_688_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LD_1RG0LD_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LE0RA_0RF0LB_1RG0LB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LE0RA_0RF0LB_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LE0RA_0RF0LB_1RG1RC_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_13 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LE0RA_0RF0LB_1RG1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_688_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LE0RA_0RF1LE_1RG0LB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
