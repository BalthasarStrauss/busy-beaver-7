(* SBC7_20197.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20197) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20197_00 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RC0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_20197_01 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RF0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20197_02 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD---_1LE1RE_0RG0LF_1LA1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20197_03 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD0RG_1LE1RE_0RC0LF_1LA1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20197_04 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD0RG_1LE1RE_0RC0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20197_05 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD1RG_1LA1RF_---0LD_1LE0RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20197_06 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD1RG_1LA1RF_---0LD_1LE0RC_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20197_07 : ~halts (TM_from_str "1RB1RE_0LC---_0LC1RD_1LE1LF_1RF0LD_0LC0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20197_08 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_0LA0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20197_09 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1LC0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20197_10 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RB0LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20197_11 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RB0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20197_12 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RB0LF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20197_13 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_1RF0RG_0LC0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20197_14 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_1RF0RG_0LG0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
