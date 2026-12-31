(* SBC7_12288.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12288) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_00 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE1LA_1LF0LC_1RC0LE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12288_01 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE1LG_1LF0LC_1RC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_02 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE1RD_1LF0LC_1RC0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_03 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RA_1RE1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12288_04 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD1LG_1RE0LF_1LD0RA_1LD0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_12288_05 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD1RA_1LE---_0LF0RB_1LA1LC_0LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_06 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LC1LE_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_07 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LC1LE_1LF1LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_08 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LC1LE_1LF1LE_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_09 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LE0LC_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_10 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LE0LC_1LF1LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_11 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LE0LC_1LF1LE_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_12 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LE1LE_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_13 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LE1LE_1LF1LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12288_14 : ~halts (TM_from_str "1RB1RG_0RC0RB_0RD0RA_1LE1LE_1LF1LE_1RC0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
