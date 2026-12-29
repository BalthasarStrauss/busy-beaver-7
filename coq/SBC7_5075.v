(* SBC7_5075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5075_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_1RA1RE_0LB0LF_0LD1LF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5075_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RB_1LE0LC_0LF1LE_1RA---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RE_---1LC_0RA1RF_1LG1LF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=101 d1a=- *)
Lemma sbc7_5075_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RE_0RA1LE_1LF0LC_1RA1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5075_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RE_1RA1LE_1LF0LC_0RF1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=010 d1=110 d1a=1 *)
Lemma sbc7_5075_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RE_1RA1LE_1LF0LC_1RA1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1LE1RD_1RA0LD_0RA1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1LE1RD_1RA0LD_0RA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA0LE_1LD1RC_0RA1LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA0LE_1LD1RC_0RA1LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA0LE_1LD1RC_0RA1LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA0LE_1LD1RC_0RA1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA0LE_1LD1RE_0RA1LD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA0LE_1LD1RE_0RA1LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5075_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD0RF_1RA0LE_1LD1RE_0RA1LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
