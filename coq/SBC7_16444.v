(* SBC7_16444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16444_00 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0LD_1RE0LA_0RB0RF_0LD1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16444_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0LD_1RE0LA_0RB0RG_0LD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16444_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0LD_1RE0LA_0RB0RG_0RD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16444_03 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RD0LD_1RE0LA_0RB0RF_0LD1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16444_04 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RD0LD_1RE0LA_0RB0RG_0LD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16444_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RD0LD_1RE0LA_0RB0RG_0RD0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16444_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RD1LA_1RA0RE_0LF0RG_1RE1RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16444_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE0RA_0LC1LF_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0LE0LA_0RC1RF_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C F [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16444_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE0RG_0LC1LF_0LD0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0LE0LG_0RC1RF_0RD0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C F [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16444_09 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_1LA1RD_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_1RA1LD_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16444_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_1LG1RD_0LD0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_1RG1LD_0RD0RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16444_11 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_1LE0RA_1RD1RD_0LD0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_1RE0LA_1LD1LD_0RD0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16444_12 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0RB_1LE0RC_0RE0LC_1LG1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0LB_1RE0LC_0LE0RC_1RG1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16444_13 : ~halts (TM_from_str "1RB1LF_1LC1RE_---1LD_1RB1RF_0RG1RB_1LC0LA_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16444_14 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA0RD_1RE0LD_0RF---_0LG1RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA0LD_1LE0RD_0LF---_0RG1LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
