(* SBC7_13800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13800_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD---_1LE1LA_0LB1LE_0RA0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13800_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD---_1LE1LA_0LB1LE_0RA0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13800_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD---_1LE1LG_0LB1LE_0RA0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13800_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD---_1LE1RG_0LB0RC_0LG0RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_1LA1LE_0RA1RG_1RE1RF_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_1LA1LE_0RA1RG_1RE1RF_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13800_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA---_1LA1RE_1LA0RF_1RD1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_0RG0LE_0RF1RE_1RC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0LF1RG_1RC0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0LF1RG_1RC0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0RB1RE_1RG0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_0RF1RE_1RC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_1LA1RG_1LE---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_1LA1RG_1RC---_0RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13800_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA0LE_1LA1RG_1RC---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
