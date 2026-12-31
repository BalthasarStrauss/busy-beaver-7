(* SBC7_19184.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19184) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_19184_00 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LD1LB_1RE1RF_0LB1RD_0RD0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_19184_01 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LE1RD_0LB1RE_1RD1RF_0RE0RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19184_02 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RC1RD_1RE0RA_0LB0RF_---0LD_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19184_03 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RC1RD_1RE0RA_0LB1RF_---0LB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19184_04 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RC1RD_1RE0RA_1LE1RF_---0LB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19184_05 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19184_06 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RD0LD_0RE1LF_1LF1RC_0RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_19184_07 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF1LD_1LE1LF_0LC0LE_0RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF1RD_1RE1RF_0RC0RE_0LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_19184_08 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF1LD_1LE1LF_0LC0LG_0RA---_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF1RD_1RE1RF_0RC0RG_0LA---_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19184_09 : ~halts (TM_from_str "1RB0RG_0LC1LB_1RF1RD_1LD1LE_0LB1LF_1RA---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RB_1LF1LD_1RD1RE_0RB1RF_1LA---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [0] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19184_10 : ~halts (TM_from_str "1RB0RG_0LC1LC_0RA1LD_0LE0LG_1LF---_1RA0RC_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19184_11 : ~halts (TM_from_str "1RB0RG_0LC1LC_1RE1RD_1LE0RB_0RF0LD_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19184_12 : ~halts (TM_from_str "1RB0RG_0LC1LC_1RE1RD_1LE1RE_0RF0LD_0RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19184_13 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LF1RD_0LE1LG_---1LC_1RA0LB_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1RF1LD_0RE1RG_---1RC_1LA0RB_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19184_14 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LF1RD_0LE1LG_---1LC_1RA0LB_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RD_1RF1LD_0RE1RG_---1RC_1LA0RB_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
