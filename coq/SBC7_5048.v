(* SBC7_5048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_1LE0RF_1RG0LD_0LD---_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_1RE1LF_0LD---_1LG0LD_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LD_1RE1LF_0LD---_1RG0LD_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0LF1LF_1RG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RB1LF_1LG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RB1LF_1RG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RE1LF_1LG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RE1LF_1RG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RF1LF_1LG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RF1LF_1RG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1LF0RC_1LG1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1LF0RC_1RG1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1LF1LF_1LG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1LF1LF_1RG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5048_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1RE1LF_1LG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
