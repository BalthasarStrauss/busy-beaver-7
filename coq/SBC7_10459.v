(* SBC7_10459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_00 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_01 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_02 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_03 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_04 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_05 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_06 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_07 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10459_08 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10459_09 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1LC_1RE0LC_0LG0RA_0RE1RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10459_10 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_---0LE_1LF0LC_1RA0LG_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10459_11 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_---0LE_1LF0LC_1RA0LG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10459_12 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10459_13 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RA1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10459_14 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1RC_0RC0LE_1RF0LC_1RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
