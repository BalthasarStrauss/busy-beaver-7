(* SBC7_12928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12928_00 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0RE_0RC1LE_1RF0LA_0RG0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12928_01 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD1LG_1LE0RA_1LF1LC_0LB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0RE_0LD1RG_1RE0LA_1RF1RC_0RB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12928_02 : ~halts (TM_from_str "1RB0LA_1RC1RA_0LD0RE_1LB0LC_1RF---_1LG0RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12928_03 : ~halts (TM_from_str "1RB0LB_0LC---_1LD0LC_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12928_04 : ~halts (TM_from_str "1RB0LB_0LC---_1LE0LD_1LC1LC_1RF0RD_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_12928_05 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1LD_0RE1LB_0LA0RF_1RG0LE_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RF1RD_0LE1RB_0RA0LF_1LG0RE_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12928_06 : ~halts (TM_from_str "1RB0LB_0LC---_1LF1LD_1LE0RE_0LC1RG_1RC1RE_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1RF1RD_1RE0LE_0RC1LG_1LC1LE_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12928_07 : ~halts (TM_from_str "1RB0LB_0LC---_1RB1LD_1LE0RE_0LF1RG_1RG0RB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LB1RD_1RE0LE_0RF1LG_1LG0LB_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12928_08 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD1LF_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD1RF_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12928_09 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_1LE1LF_0LC1RF_0RG0LA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_1RE1RF_0RC1LF_0LG0RA_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12928_10 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RD1RD_0RE---_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12928_11 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RD1RD_0RE---_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12928_12 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RD1RD_0RE1RG_1LF1RA_0LA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12928_13 : ~halts (TM_from_str "1RB0LB_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA---_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12928_14 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RE0LD_1LC1RD_1RF0RB_0RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
