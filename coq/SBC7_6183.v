(* SBC7_6183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6183_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE---_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6183_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE---_0LF1LE_1RG1RB_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6183_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE1RB_0LF1LE_1RG1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6183_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE1RF_0LF1LE_0RG1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6183_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LC1LE_1RF1LE_0RG1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6183_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LC1LE_1RF1LE_1RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6183_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LC1LE_1RF1LE_1RG1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6183_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LC1LE_1RF1LE_1RG1RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6183_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LC1LE_1RF1LE_1RG1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6183_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LC1LE_1RF1LE_1RG1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6183_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LD1LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6183_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0LC_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6183_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0LD_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6183_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0LE_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6183_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0LF_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
