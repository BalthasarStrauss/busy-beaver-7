(* SBC7_6457.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6457) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1LE_1RB1RE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1RC_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_02 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1RC_0LG1RE_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_03 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1RC_1RB1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1RC_1RB1RE_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_05 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1RE_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_06 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1LD1RE_1RB1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA0LE_1RF1RC_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA1LE_0RE0LC_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD---_1RA1LE_0RE0LC_1RB1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6457_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LB_1RA0LE_1LC1RC_---1LA_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6457_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LB_1RA0LE_1LC1RC_---1LA_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6457_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LB_1RA0LE_1LC1RC_---1LG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LE_1RA0LC_0RB---_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6457_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LE_1RA0LC_0RB---_1RB0LE_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
