(* SBC7_6999.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6999) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_1RE0RB_1LC0RF_1RE1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_01 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LE_1RE0RB_1LC0RF_1RE1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6999_02 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0LG_0RE0RB_1RF---_1RG0LC_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_0RE0RB_0RF1LC_0RG0LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6999_05 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_0RF1LC_0RG0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_06 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_0RF1LC_1RG0LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_07 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1LG1LC_0LC0LD_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_08 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1RE1LC_1RG0LD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_0LE0RB_1LF1RE_---1LC_0LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_11 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_0LF0LF_1RC0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_12 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_0RB0LF_1RC0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1LC0LF_0RE0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6999_14 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1LC0LF_1RC0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
