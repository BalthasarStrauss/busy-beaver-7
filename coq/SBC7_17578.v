(* SBC7_17578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17578_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RE0LD_1LB0LC_1RA0RF_0LC0RG_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LE0RD_1RB0RC_1LA0LF_0RC0LG_1LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17578_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0RD_1LF0LE_1RF1LG_0RB0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RE0LD_1RF0RE_1LF1RG_0LB0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17578_02 : ~halts (TM_from_str "1RB---_1LC1RC_1RF0LD_1LE0LC_1LC1LC_1RA0RG_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_1LF0RD_1RE0RC_1RC1RC_1LA0LG_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17578_03 : ~halts (TM_from_str "1RB---_1LC1RD_0RA0LD_1LE0LG_1LF0LF_0LC0RG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LA0RD_1RE0RG_1RF0RF_0RC0LG_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17578_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RB_1RE0RB_1LF0LB_0LA1LG_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LD0LB_1LE0LB_1RF0RB_0RA1RG_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17578_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0LD_1RE1LB_0RF0LG_0LA0RB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RE0RD_1LE1RB_0LF0RG_0RA0LB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17578_06 : ~halts (TM_from_str "1RB---_1LC1RE_0RB0LD_0LE1LF_0RF0LB_1RG0LA_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LB0RD_0RE1RF_0LF0RB_1LG0RA_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17578_07 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LF_1RD0RA_1RB0LG_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RF_1LD0LA_1LB0RG_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17578_08 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LF_1RD0RA_1RD0LG_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RF_1LD0LA_1LD0RG_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17578_09 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_0LE1LG_0RF0RA_1RB1LD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_0RE1RG_0LF0LA_1LB1RD_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17578_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1LA1LG_0RF0RF_1RB1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1RA1RG_0LF0LF_1LB1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17578_11 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0RA_1RD0LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0LA_1LD0RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17578_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD1RF_1LG0LB_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD1LF_1RG0RB_1RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17578_13 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_1LB0RD_0LG0LB_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_1RB0LD_0RG0RB_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17578_14 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0LD_0RE0RG_0RF0RA_1RB1LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RF0RD_0LE0LG_0LF0LA_1LB1RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
