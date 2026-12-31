(* SBC7_12561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12561_00 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_---0LE_1RA1LF_1LA0LE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12561_01 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_---0LE_1RA1LF_1LA0LE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12561_02 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0LA1LE_1LB0RF_0LB0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12561_03 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0LA1LE_1RB0RF_0LB0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12561_04 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0LA1LE_1RB0RF_0LF0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12561_05 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0LD0LE_1RA1LF_0LA0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12561_06 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0LE1LE_1RB0RF_1LB0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12561_07 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0LF0LE_1RA1LF_0LA0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12561_08 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0RF0LE_0LF0LC_1RF0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12561_09 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0RF0LE_0LF0LC_1RF1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12561_10 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0RF0LE_0LF0LC_1RF1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12561_11 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0RF0LE_0LF0LC_1RF1RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12561_12 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0RF0LE_0LF0LC_1RF1RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_12561_13 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0RF0LE_0LF0LC_1RF1RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12561_14 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0RF0LE_1RA0LF_1LD0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
