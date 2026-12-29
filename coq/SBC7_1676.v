(* SBC7_1676.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1676) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0011 d1a=1 *)
Lemma sbc7_1676_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1LF_1LF0RF_0LG0RA_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_01 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1LG_1RF0RA_1LC1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1LG_1RF0RA_1LG1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1676_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1LG_1RF0RA_1RA1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LC1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LD1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LD1RA_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LD1RA_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_12 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LD1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1LG1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1676_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_---0LD_1LE1RD_1RF0RA_1RA1RA_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
