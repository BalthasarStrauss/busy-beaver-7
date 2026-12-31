(* SBC7_11871.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11871) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_00 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1RE0LB_1RA1LE_0RG0RA_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1RE0LB_1RA1LE_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1RE0LG_1RA1LE_0RG0RA_0LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1RE1LC_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11871_04 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LB_1RA1LE_0RG0RA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_05 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LB_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_06 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LB_1RA1LE_0RG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_07 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LB_1RA1LE_0RG0RA_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_08 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1LE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1RE0LB_1RA1LE_0RG0RA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_10 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1RE0LB_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_11 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1RE0LB_1RA1LE_0RG0RA_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_12 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1RE0LB_1RA1LE_0RG0RA_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11871_13 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RB_1RE0LB_1RA1LE_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11871_14 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LC_1RE0LA_0RA1RA_0RD0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
