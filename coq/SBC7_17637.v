(* SBC7_17637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17637_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_0LE0LE_1LA1LB_1RG1LG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_0RE0RE_1RA1RB_1LG1RG_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17637_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RC0LE_1LA1LB_1RG1LG_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1LC0RE_1RA1RB_1LG1RG_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17637_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE1LE_0LF0LB_0RG0RA_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_1LE1RE_0RF0RB_0LG0LA_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17637_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LG0LD_1LE0RB_0LF1RC_1RE0RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RG0RD_1RE0LB_0RF1LC_1LE0LA_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17637_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1LE0LA_0LF0LF_1RF0RG_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1RE0RA_0RF0RF_1LF0LG_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17637_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0LD_0LE0RC_1LC1LF_0RA0LC_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RF0RD_0RE0LC_1RC1RF_0LA0RC_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17637_06 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE1LF_1RD1RF_0LG0LB_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE1RF_1LD1LF_0RG0RB_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17637_07 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB0LC_1RA0RF_0LG0RG_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RB0RC_1LA0LF_0RG0LG_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17637_08 : ~halts (TM_from_str "1RB---_1RC0LD_0LD1LB_1LE0RE_1RF0LG_1LB1RC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_0RD1RB_1RE0LE_1LF0RG_1RB1LC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17637_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RG_0LB0LE_1LF1LC_1LG0RC_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LG_0RB0RE_1RF1RC_1RG0LC_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B D [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17637_10 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0LE_1LE1RE_0RC1LF_0LE1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1LD0RE_1RE1LE_0LC1RF_0RE1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17637_11 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LF_1RE0LC_1LC1RC_0LC1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1RF_1LE0RC_1RC1LC_0RC1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17637_12 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1LG_1LE0LF_0LF1RC_0RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1RG_1RE0RF_0RF1LC_0LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17637_13 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RE_1LE0LF_0LF0RG_0RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LE_1RE0RF_0RF0LG_0LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17637_14 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RG_0LA1LE_1LC1LF_1LB0LB_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LG_0RA1RE_1RC1RF_1RB0RB_1LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
