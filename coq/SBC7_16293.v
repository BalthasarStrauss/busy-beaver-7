(* SBC7_16293.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16293) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16293_00 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_---0RB_0LF0RB_0RB0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_---0LB_0RF0LB_0LB0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16293_01 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_---0RB_0LF0RB_0RG0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_---0LB_0RF0LB_0LG0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16293_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_---0RB_0LF0RB_0RG0LC_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_---0LB_0RF0LB_0LG0RC_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16293_03 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_---0RB_0LF1RG_0RB0LC_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_---0LB_0RF1LG_0LB0RC_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16293_04 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_---0RE_0LF1LF_0RB0LC_0RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_---0LE_0RF1RF_0LB0RC_0LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16293_05 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LA1RD_---0RE_0LF1RB_0RB0LC_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RA1LD_---0LE_0RF1LB_0LB0RC_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16293_06 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LD0LC_1LE1LF_0RD---_0LG0LB_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_0RD0RC_1RE1RF_0LD---_0RG0RB_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16293_07 : ~halts (TM_from_str "1RB1LE_1LC1RG_0RA1LD_1RC0LB_1RF---_1RB0RF_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=011011 d1a=011 *)
Lemma sbc7_16293_08 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LB_0RA0LG_1RF---_0LC0RD_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16293_09 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1LE1LG_0LF---_1RG0RA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1RE1RG_0RF---_1LG0LA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16293_10 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RB0LD_1LE0RE_1LF0LA_1LA---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G B [1] [1] [1] [1] [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16293_11 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RB1LD_1RE1LA_1LF0LA_1LA---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G B [1] [1] [1] [1] [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_16293_12 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RB1LD_1RE1LA_1LF0LA_1RC---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G B [1] [1] [1] [1] [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_16293_13 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF0LD_0RE1LC_0LC0RF_0RA0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G F [1] [1] [0;0;1] [1] [1;0;0;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16293_14 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF0LD_1LE1RG_0LC1LG_1RB---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LG_1LF0RD_1RE1LG_0RC1RG_1LB---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
