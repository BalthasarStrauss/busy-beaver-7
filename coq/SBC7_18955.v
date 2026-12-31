(* SBC7_18955.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18955) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18955_00 : ~halts (TM_from_str "1RB0RD_0RC1LA_1LD1RE_0LE0RG_1RB0LF_0RC0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18955_01 : ~halts (TM_from_str "1RB0RD_0RC1LB_0LD1RG_1LE1RA_1RF0LD_1RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18955_02 : ~halts (TM_from_str "1RB0RD_0RC1LB_0RD1RE_1LA---_0RG0LF_0RC1LG_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18955_03 : ~halts (TM_from_str "1RB0RD_0RC1LB_1RD0RA_1RE0LE_0LF0LC_0LG1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18955_04 : ~halts (TM_from_str "1RB0RD_0RC1LC_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18955_05 : ~halts (TM_from_str "1RB0RD_0RC1LC_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18955_06 : ~halts (TM_from_str "1RB0RD_0RC1LC_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18955_07 : ~halts (TM_from_str "1RB0RD_0RC1LC_1RD0RA_1RE0LE_0LF0LC_0LG1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18955_08 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LA1RE_---0LE_1RG0LF_0RC1LA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18955_09 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LD1RA_0LE0LG_0RF0LB_0LA0RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18955_10 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LD1RA_0LE0RF_1RB0LB_---0RG_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18955_11 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LD1RA_0LE1LF_1RB0LB_---1RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B G A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18955_12 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LD1RG_0LE---_1LF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18955_13 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RF_1RB0RB_---0LF_1RG0LG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18955_14 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RG_0RB---_0LF0RA_1RE0LG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.
