(* SBC7_1913.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1913) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1913_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE0RB_1RC1RF_0RA1LG_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1913_01 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE0RB_1RG1LF_0RA---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1913_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE0RD_1RC1LF_0RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_03 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE0RG_1RC1LF_0RA---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_04 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE1LG_1RC0LC_0RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_05 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE1LG_1RC1LF_0RA---_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE1LG_1RC1LF_0RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RF_1LE1RG_1RC1LF_0RA---_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC0LF_0LD---_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1913_09 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC0RF_1LG1LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_10 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC1LF_0RA---_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_11 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC1LF_0RF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC1LF_0RF1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1913_13 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC1LF_0RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_1913_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD0RG_1LE0RB_1RC1LF_0RG---_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
