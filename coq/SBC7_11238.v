(* SBC7_11238.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11238) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11111 *)
Lemma sbc7_11238_00 : ~halts (TM_from_str "1RB1RD_0LC1RE_0LE0LD_1RE0RB_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11238_01 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LA0LD_1LC0RA_0LE0RF_1RG---_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11238_02 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LD1RD_0RE0LF_1RC0RG_1LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11238_03 : ~halts (TM_from_str "1RB1RD_0LC1RE_1LD1RD_0RE0LF_1RC0RG_1LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_11238_04 : ~halts (TM_from_str "1RB1RD_0LC1RF_---0LD_0RE1LE_1LA0RG_1LC1RD_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11238_05 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RA1LD_0LE0RB_1LB1RG_0LA0RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11238_06 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RA1LD_0LE1LG_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11238_07 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RC0LD_1LE0RG_1RF1LC_1LD0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11238_08 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RF0LD_1LE0RC_1LA1LD_1LG0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11238_09 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RF1RD_1LE---_1RF0LC_0LG0RA_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11238_10 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RF1RD_1LE0RG_1RF0LC_0LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11238_11 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA0LD_0RE0RG_0RC0RF_1RA0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11238_12 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA0LD_0RE0RG_0RC0RF_1RA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11238_13 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA0LD_0RE0RG_0RC0RF_1RA0RB_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11238_14 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA0LD_0RE0RG_0RC0RF_1RA1LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
