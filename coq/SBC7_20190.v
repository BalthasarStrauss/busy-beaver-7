(* SBC7_20190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20190_00 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_0RE1LF_0LG0RA_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_20190_01 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_0RE1LF_0LG0RA_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_02 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_0RF1LF_0LG0RA_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_03 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_0RF1LF_0LG0RA_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_04 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_1LD1LF_0LG0RA_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_05 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_1LD1LF_0LG0RA_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_06 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_1LD1LF_0LG0RA_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_07 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_1LD1LF_1LG0RA_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_08 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD---_1RF0LE_1LD1LF_1LG0RA_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_09 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1LE_1RE0LC_1LF0RA_0RD1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_10 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1RC_1RF0LE_0LG1LF_0LC0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20190_11 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1RC_1RF0LE_1LG1LF_0LC0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20190_12 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1RG_0RF0LE_1LB1LF_1LE0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20190_13 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1RG_1RF0LE_0RE1LF_0LC0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20190_14 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LD1RG_1RF0LE_0RF1LF_0LC0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
