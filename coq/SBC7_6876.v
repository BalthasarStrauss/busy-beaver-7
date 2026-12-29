(* SBC7_6876.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6876) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_00 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1LD_1RA0LE_0LC1LF_0RB---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_01 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1LD_1RA0LE_0LC1RF_0RF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_02 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1LD_1RA0LE_0LC1RF_1RF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_03 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1LD_1RA0LE_1RF1RE_0LF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_04 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1LD_1RA1LE_0RE0LF_0LC---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_05 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1LD_1RA1LE_0RE0LF_0LC---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_06 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RA0LE_0LC1RF_0RD---_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_07 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RA0LE_0LC1RF_0RF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_08 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RA0LE_0LC1RF_0RF0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_09 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RA0LE_0LC1RF_1LE0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6876_10 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RC_1RF0LE_0LC1RF_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_11 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0LE_0LE0LG_1LF0RD_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_12 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0LE_0LE0LG_1LF1LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_13 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0LE_0LE0LG_1RD1LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6876_14 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0LE_1LB0LG_0RD1LF_1RA0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
