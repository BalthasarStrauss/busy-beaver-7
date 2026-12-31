(* SBC7_13595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13595_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RE_1RD1RE_1RB1LF_0RA0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13595_01 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_1RC0LE_0RA1LE_0LE1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_13595_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_1RC0LE_0RA1LE_1RB1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=110 d1a=- *)
Lemma sbc7_13595_03 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RF_1RF1LE_1RB1LC_0RB0LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;1] [1] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13595_04 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RD_1LA0RE_0RA0RF_1RD0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13595_05 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_0LA1LA_0RF---_1RG0LC_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13595_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_0LA1LA_0RF---_1RG0LC_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G A [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13595_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_1RF0LC_1LA0RB_---1RB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=001011 d1a=- *)
Lemma sbc7_13595_08 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RF_1LE0LD_0LA0RF_0RA1RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13595_09 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD---_0LE0RB_0LF1LE_1RF1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13595_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD---_0LE0RF_0LF1LE_1RA1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13595_11 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LE_1LC0RF_0LA1RD_1LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13595_12 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0RF_0LE---_1LB1LE_0RB1RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13595_13 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0RF_0LE---_1LB1LE_0RF1RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_13595_14 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1LE_1LC0LF_0LG1LF_---0RA_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LG_1LD1RE_1RC0RF_0RG1RF_---0LA_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.
