(* SBC7_14498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14498_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA1LE_0LF0LB_0RG1RF_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14498_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA1LE_0LF1LF_0RG1RF_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14498_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA1LE_0LF1LG_0RA1RG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14498_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_---0LD_1RA1LE_0RE0LF_1LG1LC_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14498_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LC0LD_0LE0RG_1RF0LF_0RA1RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14498_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LF0LD_1RA0RE_0LC---_0LG0RB_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14498_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LG0LD_1RA0LE_1LF0RB_1RA0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14498_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LG0LD_1RA1LE_0RE1LF_0RF0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14498_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LG0LD_1RA1LE_0RE1LF_0RG---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14498_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RA0LD_1LE0RC_0LF---_1RG1LF_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14498_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RF0LD_1RA0RE_0LF---_1LG1LD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14498_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1LE0RC_0LF---_1RG0LB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14498_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1LE0RC_0LF---_1RG0LB_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14498_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RG0LD_1RA1LE_0RE0LF_0RG---_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14498_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1RB_0LE0RG_0LF---_1RA1LD_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B B [0] [1] [0;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;0;0;0] 15000%N. Qed.
