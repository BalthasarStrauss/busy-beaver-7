(* SBC7_11984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_00 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_0LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_01 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_02 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_0LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_03 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_1LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_04 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_05 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_06 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_07 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_08 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_1RG0RE_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_09 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_1RG0RE_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11984_10 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RF_1RA0RD_1RG0RE_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11984_11 : ~halts (TM_from_str "1RB1RF_1LC---_0LD1LC_1RE1RG_0RA0RB_0RG1RE_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11984_12 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0RD_0RA0LB_1RD1LC_1RG0RC_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11984_13 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0RD_0RA0LB_1RD1RB_1RG0RC_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11984_14 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0RD_0RF1LB_1RD1LC_0LC1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
