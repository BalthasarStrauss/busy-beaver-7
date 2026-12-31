(* SBC7_14973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14973_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1RC_1RB0LC_1RA0LC_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14973_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LE1LD_0LC1RA_0RD1LE_1LB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14973_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LE1LD_0LC1RA_0RD1LE_1LD1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14973_03 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RD1LC_---0RE_1LF1LB_1RG0RG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14973_04 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RD1LC_---0RE_1LF1LB_1RG0RG_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14973_05 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RD1LC_---1RE_1RA1LB_1RG0RG_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14973_06 : ~halts (TM_from_str "1RB0RF_0LC0RE_1RE1LD_1RB1LD_1RA1LB_0RB1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14973_07 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LA0LD_0RE0LG_1RF1RB_1LD1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_0RA0RD_0LE0RG_1LF1LB_1RD1RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14973_08 : ~halts (TM_from_str "1RB0RF_0LC0RF_0RA1LD_0LE0LG_1RC0LC_1LB1RE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14973_09 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LA1LD_1LE---_1LC0LG_0RA1RE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LF_1RA1RD_1RE---_1RC0RG_0LA1LE_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14973_10 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LE0RD_0RB0LC_1RA1LG_1RC---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14973_11 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LE0RD_0RB0LD_1RA1LG_1RC---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14973_12 : ~halts (TM_from_str "1RB0RF_0LC0RF_1RD1LB_0RE0LA_1LB1RC_0RD1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14973_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1LC_1RE0LE_0RA0LC_1LA---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14973_14 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1RD_1LE0LG_1RA0LB_1RG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.
