(* SBC7_15804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15804_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RG_0LC1LE_0RF---_0RC0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15804_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RG_0LC1LE_0RF---_1RB0LC_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15804_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0LD_0LE0RA_1LA1LF_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD0RD_0RE0LA_1RA1RF_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15804_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0LD_0LE0RA_1LA1LF_0LG---_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD0RD_0RE0LA_1RA1RF_0RG---_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15804_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0LD_0LE0RA_1LA1LF_0LG---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RD0RD_0RE0LA_1RA1RF_0RG---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_15804_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_0LC0LE_1RF0RE_1RG---_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_15804_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LA_0LC1LE_0RF0LG_0RB1RE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15804_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RG_0LE0LF_1LA1RF_0RD0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15804_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD1RG_1RE0LD_0LF1RF_1RC1LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15804_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RF_0LF1LE_0LA0LD_1RB1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15804_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RG_1LF1RE_---0RD_0LA0LA_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_15804_11 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RF_0LG1LE_0RB0RB_0RD0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_15804_12 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RF_0LG1LE_0RB0RD_0RD0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_15804_13 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA1RF_0LG1LE_1RD0RB_0RD0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15804_14 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LD0RG_0LA1RE_0RF1LE_1LD1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
