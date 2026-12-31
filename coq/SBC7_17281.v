(* SBC7_17281.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17281) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17281_00 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE0RF_1RB0LB_0LC0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17281_01 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE1LA_1RB0LB_0LC---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17281_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE1LB_1RB1LD_0RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17281_03 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RF_0LE---_0LA1LE_0LG0LC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17281_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RG_0LE0RB_1RB1LA_0LC---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17281_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RG_0LE0RB_1RB1LA_0LC---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17281_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LE_0LC1RF_1LC1LE_1RC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17281_07 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LE_1LC1RF_1LC1LE_1RC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17281_08 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LE_1RE0RF_1LC1LB_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17281_09 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD0LE_1RE0RF_1LC1LB_1RA0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17281_10 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LG_0LE---_1LB0LF_0LF1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17281_11 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD1RA_0RE0RB_1LF0LB_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17281_12 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17281_13 : ~halts (TM_from_str "1RB1RG_0RC0RG_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17281_14 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
