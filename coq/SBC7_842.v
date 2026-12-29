(* SBC7_842.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 842) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_842_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA0LC_1RG0RF_0RD0RB_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1LC_0RB0RF_0LC0RG_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1LC_0RB0RF_0LC0RG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_842_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1LC_0RB0RF_1RG0RB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_842_04 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1LC_0RB0RF_1RG0RB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_0LC0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_0LE0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_842_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RE_0RG0RF_1RB0RD_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_11 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RA1RF_0RB0RF_0LC0RG_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_842_12 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RD1RE_0RG0RF_1RB0RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_842_13 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LD_1RE1LF_0RB0RE_0LG0LA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RD_1LE1RF_0LB0LE_0RG0RA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_842_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LD1LD_1RE1LG_0RB0LF_0LD0RD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RD1RD_1LE1RG_0LB0RF_0RD0LD_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
