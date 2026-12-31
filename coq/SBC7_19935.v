(* SBC7_19935.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19935) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19935_00 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD0LF_0RE---_1LF0RG_0LA1LD_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1LD0RF_0LE---_1RF0LG_0RA1RD_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19935_01 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD0LF_0RE---_1LF0RG_0LA1RD_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1LD0RF_0LE---_1RF0LG_0RA1LD_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19935_02 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD1LD_0LE0RF_1LC0LE_1RA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1LD1RD_0RE0LF_1RC0RE_1LA1LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19935_03 : ~halts (TM_from_str "1RB1LG_0LB1LC_1LD0RA_1RE0RB_1RG1RF_0RD0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_19935_04 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD1RD_1LE1RB_1RC0LF_---0LA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD1LD_1RE1LB_1LC0RF_---0RA_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19935_05 : ~halts (TM_from_str "1RB1LG_0LC---_0LA0RD_1RE0RC_0RF1RC_1LC1RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RA0LD_1LE0LC_0LF1LC_1RC1LE_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19935_06 : ~halts (TM_from_str "1RB1LG_0LC---_0LD1RD_0RE0LE_1LF0RG_0LA1RB_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0RD1LD_0LE0RE_1RF0LG_0RA1LB_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_19935_07 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_1RE0LA_0RF0RD_1LG1RA_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19935_08 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_1RE0RB_1LF0LC_1LC1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_1LE0LB_1RF0RC_1RC1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19935_09 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RC_0RE0RC_1RF1RA_0LA0LG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19935_10 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RC_0RE0RC_1RF1RA_0LA0RG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19935_11 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RC_0RE0RC_1RF1RA_1RG0LA_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19935_12 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RD_0RE0LF_1LF0RF_0LA1RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LD1LD_0LE0RF_1RF0LF_0RA1LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19935_13 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_1LE0RE_0LA1RF_0RD0LE_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_1RE0LE_0RA1LF_0LD0RE_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19935_14 : ~halts (TM_from_str "1RB1LG_0LC---_1LD1RD_1LE0RE_0LA1RF_0RD0LE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1RD1LD_1RE0LE_0RA1LF_0LD0RE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
