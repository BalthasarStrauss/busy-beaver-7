(* SBC7_12099.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12099) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LB_0RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LB_0RG---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LB_0RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LB_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LD_0RG---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LD_0RG---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12099_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LD_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0LD_0RG---_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0RA_0RG---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0RA_0RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0RA_0RG---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0RA_0RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA0RA_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12099_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD0LC_1RE1LC_0RA1RA_0RG---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_12099_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LB_1RC0RA_---1RD_1LG1LD_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
