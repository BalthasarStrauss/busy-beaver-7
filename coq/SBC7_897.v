(* SBC7_897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_00 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_0RD1RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_897_01 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_0RD1RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_0RD1RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_03 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_0RD1RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_04 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_1RB1RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_897_05 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_1RB1RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_06 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_1RB1RA_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_07 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LG_0RD1RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_897_09 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1LG_1RB1RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_897_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_0LF1RA_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_897_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_0LF1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_897_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_0LF1RA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_897_13 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_1RB1RA_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_897_14 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_1RB1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
