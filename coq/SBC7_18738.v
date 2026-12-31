(* SBC7_18738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18738_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RA_1RE0LD_0LF0RA_1RE1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18738_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RF_0LE1LE_1RA0RF_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18738_02 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LB_1LE1LB_0LF1LE_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0RB_1RE1RB_0RF1RE_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18738_03 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LF_1RE0RA_0LA---_1LC1RF_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18738_04 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0LF_1RE0RA_0LC---_1LC1RF_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18738_05 : ~halts (TM_from_str "1RB0LF_1RC1LA_0LD0RD_1RF1RE_0LC---_1LB1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18738_06 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0RE_1RE---_1RF0RE_1LB1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18738_07 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0RG_1LE---_0RA0RB_1LB1RE_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18738_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD0RG_0RE0RG_1RF0LF_1LA---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18738_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RE_1LB0RG_1LA0RC_1RA0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18738_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD1LF_1RE0RG_1RF1RD_1LA0LC_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18738_11 : ~halts (TM_from_str "1RB0LF_1RC1LD_0LD0RF_---1RE_1LA0RB_1RB1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18738_12 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD---_1LE0RE_0LB0RF_0LB1LG_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD---_1RE0LE_0RB0LF_0RB1RG_1LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18738_13 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RE_0LB0RF_0LB1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18738_14 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LA_1LE0RE_0LB1LF_0RG---_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD0RA_1RE0LE_0RB1RF_0LG---_0RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
