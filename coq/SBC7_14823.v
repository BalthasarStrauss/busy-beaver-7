(* SBC7_14823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14823_00 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RA1RD_1LE---_0LG0LF_1LE0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14823_01 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RA1RD_1LE---_0LG0LF_1LE1RB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14823_02 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD0LB_1RE1RF_1LD0RF_1RA1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14823_03 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LB_0RA1LA_0LF0RD_1RC---_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14823_04 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LC_1RE0LA_1LB1RF_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14823_05 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RE0LD_0LC1RF_0RF1RB_1LC---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14823_06 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RE0LD_0RB0LE_0RF1LC_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14823_07 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RE1LD_1LB1LC_0RD0LF_0LB0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1LE1RD_1RB1RC_0LD0RF_0RB0LC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14823_08 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RG0LD_1LE---_1RF0LB_1LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1LG0RD_1RE---_1LF0RB_1RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14823_09 : ~halts (TM_from_str "1RB0RE_0RC---_0LD0LB_1RE0LF_1LA1LF_0LG0RF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0RD0RB_1LE0RF_1RA1RF_0RG0LF_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14823_10 : ~halts (TM_from_str "1RB0RE_0RC---_0LD0RF_1RE0LF_1LA1LF_0LG1LB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0RD0LF_1LE0RF_1RA1RF_0RG1RB_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14823_11 : ~halts (TM_from_str "1RB0RE_0RC---_0LD1LC_1LE0LF_1RG0LA_0RE0LB_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0RD1RC_1RE0RF_1LG0RA_0LE0RB_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14823_12 : ~halts (TM_from_str "1RB0RE_0RC---_0LD1RB_0LA1LE_1RF0RC_0RG0LF_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14823_13 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0RA_1LD0LE_1RC0LF_1LG1RD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_0LD0LA_1RD0RE_1LC0RF_1RG1LD_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14823_14 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0RB_1LE1RA_0LF1RA_0LG1LE_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
