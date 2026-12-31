(* SBC7_18934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18934_00 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1LG_1LE0RB_1RC0LB_0RF0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18934_01 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1RG_1LE0RB_1RA0LB_0RF0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18934_02 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1RG_1LE0RB_1RC0LB_0RF0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_18934_03 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD1RF_1LB0LE_0RD1LC_1LA0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18934_04 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RB_1RE0LE_1LD1LF_0LG1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18934_05 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RB_1RE0LG_0RF0LB_0LG---_1LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18934_06 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RB_1RE0LG_0RF0LB_1LC---_1LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18934_07 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RB_1RE0LG_0RF1RB_0LG---_1LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18934_08 : ~halts (TM_from_str "1RB0RC_1RC1RA_0RD0RB_1RE0LG_0RF1RB_1LC---_1LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18934_09 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0LE_1LC0RB_0LD1LF_0LG0LE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18934_10 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0LE_1LC0RB_0LD1LF_1LG0LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18934_11 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0LE_1LC0RB_0LD1LF_1LG0LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18934_12 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0LG_0RE0RB_0LF---_1LC0LG_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18934_13 : ~halts (TM_from_str "1RB0RC_1RC1RC_1LD1RD_1RE0RA_1RG0LF_0LA1LF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18934_14 : ~halts (TM_from_str "1RB0RC_1RC1RD_0LB0RE_1RE0LD_1LF1RG_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
