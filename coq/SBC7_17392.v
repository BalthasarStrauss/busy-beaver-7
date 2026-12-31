(* SBC7_17392.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17392) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17392_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LF0RD_0LA1LE_0RB0LC_1LD1LG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RF0LD_0RA1RE_0LB0RC_1RD1RG_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17392_01 : ~halts (TM_from_str "1RB---_1LC1RE_0RA1LD_0LC0LG_0RC0RF_1LB1RF_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA1RD_0RC0RG_0LC0LF_1RB1LF_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17392_02 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LB_1RE0LE_1LG0RF_0LB0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RB_1LE0RE_1RG0LF_0RB0LA_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17392_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LG0LB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RG0RB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17392_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB1LF_0RD0RA_0LG0LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LB1RF_0LD0LA_0RG0RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17392_05 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_1LE1RE_1LF0LG_1LA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LE0RD_1RE1LE_1RF0RG_1RA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17392_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1LE0LA_1RF0LG_0RB0RC_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1RE0RA_1LF0RG_0LB0LC_1LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17392_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1LE0LA_1RF0LG_0RB1LE_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RC_1RE0RA_1LF0RG_0LB1RE_1LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17392_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LA0LD_1LE0LD_1RB1LG_1LB0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RA0RD_1RE0RD_1LB1RG_1RB0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17392_09 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE0LE_1LA1LB_1RG1LG_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE0RE_1RA1RB_1LG1RG_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17392_10 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0LE1LG_0RA---_0RD0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0RC_0RE1RG_0LA---_0LD0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17392_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LF1LD_1LE0RA_0LC0LF_0RG0RE_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RF1RD_1RE0LA_0RC0RF_0LG0LE_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17392_12 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_0LF1RE_0LB0RC_0LA0LG_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_0RF1LE_0RB0LC_0RA0RG_0LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17392_13 : ~halts (TM_from_str "1RB---_1RC0LG_0LD1LA_1RG0LE_0RD1LF_0LE1LC_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0RD1RA_1LG0RE_0LD1RF_0RE1RC_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17392_14 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0LA1LE_1LF1RE_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0RA1RE_1RF1LE_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
