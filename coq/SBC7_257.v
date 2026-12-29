(* SBC7_257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_00 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_1RF0RG_0RD0LC_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_01 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_1RF0RG_0RD0LD_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_02 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0LA0LC_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_03 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0LA0LE_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_257_04 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0RC0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_05 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1LB0LA_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_06 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1LC0LA_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_07 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1LE0LA_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_08 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RA0LA_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_09 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RA0LA_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_10 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RA0LA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_257_11 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RA0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_257_12 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RB0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_257_13 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RB0LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_257_14 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_1RB0LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
