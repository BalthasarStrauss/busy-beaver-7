(* SBC7_18892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18892_00 : ~halts (TM_from_str "1RB0RC_0LC---_0RG0LD_1RE1LD_0LF1LC_0RA1RC_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18892_01 : ~halts (TM_from_str "1RB0RC_0LC---_0RG1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18892_02 : ~halts (TM_from_str "1RB0RC_0LC---_1LE0LD_1LC1RF_0RD0RF_1LC1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18892_03 : ~halts (TM_from_str "1RB0RC_0LC---_1LF0RD_0RE0LG_0LF1LG_1LG0LD_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1RF0LD_0LE0RG_0RF1RG_1RG0RD_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18892_04 : ~halts (TM_from_str "1RB0RC_0LC---_1LF1RD_1RE0LG_0RC0RG_0LD1RA_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18892_05 : ~halts (TM_from_str "1RB0RC_0LC---_1RD0LD_1LE0RG_1RA1LF_0RC0LD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18892_06 : ~halts (TM_from_str "1RB0RC_0LC---_1RD0LD_1LE0RG_1RA1LF_0RF0LD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18892_07 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_0RD0LE_1LF0RG_1RA1LD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18892_08 : ~halts (TM_from_str "1RB0RC_0LC---_1RF0LD_1LE1RD_1RA0LD_1RE0RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18892_09 : ~halts (TM_from_str "1RB0RC_0LC---_1RG0RD_0LE1RG_1RD0LF_1LE1RF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18892_10 : ~halts (TM_from_str "1RB0RC_0LC0LC_0LF1RD_0RE0LB_1LC1LG_1RD1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RC_0RF1LD_0LE0RB_1RC1RG_1LD1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18892_11 : ~halts (TM_from_str "1RB0RC_0LC0LC_0RF1LD_0LE0RA_1RC1RG_1LD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18892_12 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RF1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18892_13 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_18892_14 : ~halts (TM_from_str "1RB0RC_0LC0LD_1LG1LD_0RE0LB_1RA0RF_0RE1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.
