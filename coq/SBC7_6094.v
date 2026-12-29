(* SBC7_6094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6094_00 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LC_1RE1LC_1LG0RB_1RG0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_01 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_0RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_02 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_0RG0RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_03 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_0RG0RA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_04 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_0RG0RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_05 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_0RG0RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_06 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_1RG0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_07 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_1RG0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_08 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LD_0LE1LD_1RE1RB_1RG0RA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6094_09 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LG_0LE1LD_1RA1RF_0RC0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6094_10 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LG_0LE1LD_1RE1RB_0RG0RA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6094_11 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0RE_1RF0LC_0LB0RG_0LE0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6094_12 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0RE_1RF0LC_0LB0RG_1LE0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_6094_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RC_1RB0LE_0RG0LC_1RA---_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_6094_14 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD1RC_1RB0LE_0RG0LC_1RA---_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [0;1] 15000%N. Qed.
