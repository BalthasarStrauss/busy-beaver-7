(* SBC7_6219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6219_00 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD0LB_1LE0RG_0LE0LF_1LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6219_01 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD0LE_1LE0RG_0LE0LF_1LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6219_02 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD0RA_1LE0LD_0LF1LE_1RF1RC_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6219_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD0RD_1LE0RG_0LE0LF_1LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_6219_04 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD0RE_1LE0RG_0LE0LF_1LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0LA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0LC_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_07 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0LC_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_08 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0LC_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_09 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0LG_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_10 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0LG_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_11 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0LG_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_12 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_13 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_6219_14 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LB0LD_0LE---_1RF1LC_0RA0RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
