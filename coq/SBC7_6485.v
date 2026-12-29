(* SBC7_6485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_00 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1RF1LE_0LD1LC_0RB1LA_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_01 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1RF1LE_0LD1LE_0RB1LA_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_02 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1RF1LE_0LD1LE_0RB1LA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD---_1RF1LE_0RE1LC_0RB1LA_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6485_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD0LA_0LF0LE_1LC1LD_0RA---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_0RD0RA_0RF0RE_1RC1RD_0LA---_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD0LE_1RF1LC_0LD1LE_0RB0LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6485_06 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD0LE_1RF1LC_0LD1LE_0RB1LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6485_07 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD0RE_1LB1LD_---1LF_0RB1LA_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6485_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LC_1RE1RD_1RF0LC_0LE1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6485_09 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LC_1RF1RE_0LC---_0RB1LA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LE_1RF1LC_0LD---_0RB1LA_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_11 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LE_1RF1LC_0RD---_0RB1LA_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_6485_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1RE_1RB1LC_0RA1LE_0RC0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6485_13 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1RE_1RF1LC_---1LD_0RB1LA_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6485_14 : ~halts (TM_from_str "1RB0RF_1RC1RG_0RD---_0LE0LE_0LF1LE_1RA1RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
