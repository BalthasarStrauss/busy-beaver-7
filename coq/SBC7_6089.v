(* SBC7_6089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6089_00 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0LE_0RG0LE_0LD1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6089_01 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0LE_0RG0LE_0RA1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6089_02 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0LE_1RG0LE_0RA1LF_1RA0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6089_03 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RG_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6089_04 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RG_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_6089_05 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB1RE_0RG0LE_0LD1LF_1RA0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6089_06 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0RF_1RB0RA_0LF1RB_1LG0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_6089_07 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD1RE_0RA1RC_0LF---_1RA0LG_1LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6089_08 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_0RG0LE_1LF1LF_1RG0LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_6089_09 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_6089_10 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_6089_11 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_6089_12 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6089_13 : ~halts (TM_from_str "1RB0RE_1RC1RE_0LD1LA_1RF1LC_0RG0LC_0RB---_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6089_14 : ~halts (TM_from_str "1RB0RE_1RC1RE_0RD0RG_1LE0RB_0LF0LD_1RB1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
