(* SBC7_6482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6482_00 : ~halts (TM_from_str "1RB0RF_1RC1RD_1RD1RA_0RE0RE_1LF0RA_0LG---_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6482_01 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD---_1LG0LE_1RF0LF_1RA1RD_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_6482_02 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LB_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6482_03 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LB_0LF0LE_1RF0RC_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_6482_04 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LE_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_6482_05 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LF_0LG1LB_1RF1LF_0RA0LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6482_06 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LF_1RF1LE_1RF0LC_0RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6482_07 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LF_1RF1LE_1RF0LC_0RA1LG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6482_08 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LF_1RF1LE_1RF0RD_0RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6482_09 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LF_1RF1LE_1RF1RF_0RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_6482_10 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0RB_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_6482_11 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0RB_0LF0LE_1RF0RC_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_6482_12 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RA_1LB0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_6482_13 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RC_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_6482_14 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD1RE_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.
