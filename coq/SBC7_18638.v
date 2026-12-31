(* SBC7_18638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18638_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LA0RC_0LA1RD_1RG1RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18638_01 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LA1LF_0LA1RD_1LF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18638_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LA1LF_0LA1RD_1RG1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18638_03 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0LF_1RE0RA_1LC1RG_1LD1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18638_04 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD1RF_1LB1RE_0LE0RC_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18638_05 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18638_06 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RG_1LA0RE_1RC1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18638_07 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_18638_08 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RG_0RE0RA_1LF1RF_0LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C D [0] [1] [1;0;0] [1] [1;0;1;0;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18638_09 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD1RG_1LA0RE_0RG1RF_0RB---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18638_10 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD---_1RF0LE_1LD1LA_1RG0RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18638_11 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD---_1RF0LE_1LD1LA_1RG0RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18638_12 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RE_1RG0LE_1RB1LA_---1LD_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18638_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0LA_0RC1LD_---0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18638_14 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0LA_1RC1LD_---0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
