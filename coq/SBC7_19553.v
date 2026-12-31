(* SBC7_19553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19553_00 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LE0RD_0RB0LG_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19553_01 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LE0RD_0RB1LE_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19553_02 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RE1LD_0LB1LG_0RF0RA_1RB0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19553_03 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RE1LD_0LB1LG_1RF0RA_0LE1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19553_04 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RE1LD_0LB1LG_1RF0RA_0LF0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19553_05 : ~halts (TM_from_str "1RB1LD_0RC---_0LD0RB_0RE0LG_1RF0LE_1RG1RA_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_19553_06 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RC_0LA1RE_0RF1LE_1RA1RG_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19553_07 : ~halts (TM_from_str "1RB1LD_0RC---_0RD---_1LE0RG_0LF0LG_0LA0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD---_1RE0LG_0RF0RG_0RA0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19553_08 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LC_1LE0RG_0LF0RC_0LA0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RC_1RE0LG_0RF0LC_0RA0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19553_09 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LE_1LE0RG_0LF0LF_0LA1LB_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RE_1RE0LG_0RF0RF_0RA1RB_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19553_10 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LE_1LE0RG_0LF0LG_0LA1LB_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RE_1RE0LG_0RF0RG_0RA1RB_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19553_11 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0LG_1LE0RG_0LF1LB_0LA0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0RG_1RE0LG_0RF1RB_0RA0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19553_12 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LE_1LD1LE_0RF1LG_1LC0LA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RE_1RD1RE_0LF1RG_1RC0RA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19553_13 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RF_1LE0RG_0LF0RA_0LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LF_1RE0LG_0RF0LA_0RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19553_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RD_0LE0LG_1RF1LC_0RC1RA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LD_0RE0RG_1LF1RC_0LC1LA_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
