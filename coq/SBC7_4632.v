(* SBC7_4632.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4632) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4632_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LE_1RA0LC_1RE0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4632_01 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LE_1RA0LC_1RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4632_02 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LE_1RA0LC_1RG0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4632_03 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LF_1RA0LD_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4632_04 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_0RE0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4632_05 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_0RE0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4632_06 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_0RE0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4632_07 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_1RE0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4632_08 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_1RE0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4632_09 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_1RE0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4632_10 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_1RE0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4632_11 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0LG_1RA0LC_1RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4632_12 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0RE_1RA0LC_---0RG_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4632_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0RE_1RA0LC_---1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4632_14 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LD_1LE0RE_1RA0LC_---1RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
