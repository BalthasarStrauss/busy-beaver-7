(* SBC7_18700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18700_00 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_0LE---_0LF0RE_1LA0LB_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18700_01 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0LG_1LE0RF_1RC0LF_1RC1LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18700_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0RF_1RE0RA_1LA---_1LG1LG_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [1;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18700_03 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD0RG_0RE0RC_1RF0LF_1LA1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18700_04 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD0RG_1RE0RC_1LE0LA_1LA1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18700_05 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1RG_1RE0RC_1LE0LA_1LA1RF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18700_06 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD---_1RE1RG_0LF0RD_1LA1RF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18700_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD---_1RE1RG_1LA0RD_1LA0RC_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18700_08 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD---_1RE1RG_1LA0RD_1LA1RE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18700_09 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RE_1LC1RG_0RB1RC_0LB1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D E [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18700_10 : ~halts (TM_from_str "1RB0LF_0RC1RE_0LD1RE_1LE---_0LF1LF_1LG0RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_0RD1LE_1RE---_0RF1RF_1RG0LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18700_11 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD1RG_0LE0RF_1RF1RC_0RA0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18700_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0LB0RD_1LA0LG_1LE0RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD---_0RB0LD_1RA0RG_1RE0LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18700_13 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LF_0LB0RD_1LC0LG_1LE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD0RF_0RB0LD_1RC0RG_1RE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18700_14 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD---_0LE0RF_1LA1RE_1RG0RC_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.
