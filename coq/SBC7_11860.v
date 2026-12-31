(* SBC7_11860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=101 d1a=101 *)
Lemma sbc7_11860_00 : ~halts (TM_from_str "1RB1RF_0LB1RC_1LD1RA_---1LE_1LF0RG_1LG0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1LC_1RD1LA_---1RE_1RF0LG_1RG0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_11860_01 : ~halts (TM_from_str "1RB1RF_0LB1RC_1RD0LG_0LE0RA_0RF0LA_1RG---_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_02 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA1LE_0RG0RA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_03 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_04 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA1LE_0RG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_05 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA1LE_0RG0RA_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_06 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1RE0LB_1RA1LE_0RG0RA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_07 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1RE0LB_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_08 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1RE0LB_1RA1LE_0RG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_09 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1RE0LB_1RA1LE_0RG0RA_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_10 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1RE1LF_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE0LB_1RA1LE_0RG0RA_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE0LB_1RA1LE_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE1LC_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11860_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1RE0LB_1RA1LE_0RG0RA_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
