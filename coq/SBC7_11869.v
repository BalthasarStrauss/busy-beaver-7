(* SBC7_11869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_00 : ~halts (TM_from_str "1RB1RF_0LC---_0RD1LD_1RE0LB_1RA1LE_0RG0RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA1LE_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA1LE_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA1LE_0RG0RA_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_04 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA1LE_0RG0RA_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_05 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA1LE_0RG0RA_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_06 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA1LE_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11869_07 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA1LE_0RG0RA_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_08 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA1LE_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11869_09 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA1LE_0RG0RA_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA1LE_0RG0RA_0LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE1LF_1RA1LE_0RG0RA_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_12 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LB_1RA1LE_0RG0RA_0LC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_13 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LB_1RA1LE_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11869_14 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1RE0LB_1RA1LE_0RG0RA_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
