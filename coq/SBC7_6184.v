(* SBC7_6184.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6184) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0LG_0LF1LE_1RF1RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RA_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RC_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RD_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6184_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RG_0LF1LE_1RF1RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
