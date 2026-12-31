(* SBC7_17694.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17694) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17694_00 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE1LE_0LC0LE_0RG0LD_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE1RE_0RC0RE_0LG0RD_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17694_01 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1LE1LE_0LC0LE_0RG1LG_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1RE1RE_0RC0RE_0LG1RG_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17694_02 : ~halts (TM_from_str "1RB---_1LC0RB_0RG0LD_1LE1LF_0RF0LC_1RB1LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0LG0RD_1RE1RF_0LF0RC_1LB1RA_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17694_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LC1LA_1LF1RE_1RB1LG_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LE0RD_0RC1RA_1RF1LE_1LB1RG_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17694_04 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_0LC1LA_1LF0RE_1LG1RB_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_0RC1RA_1RF0LE_1RG1LB_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17694_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1RB_1RE1LG_1LF1RB_1LD0LF_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RA1LB_1LE1RG_1RF1LB_1RD0RF_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17694_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RD_1RA1LE_0LF0LG_0LG0LC_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RE0LD_1LA1RE_0RF0RG_0RG0RC_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17694_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LF1LD_0RE1RB_1LB1LC_1RC1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF1RD_0LE1LB_1RB1RC_1LC1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17694_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RA_0LE0RB_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LA_0RE0LB_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17694_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RA_0LE1LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LA_0RE1RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17694_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RF_1RB1LD_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LF_1LB1RD_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17694_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LB_0LB0LE_0RA1LF_0LG0LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RB_0RB0RE_0LA1RF_0RG0RF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17694_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LB_0LB0LE_0RA1LF_0LG0LF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RB_0RB0RE_0LA1RF_0RG0RF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17694_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LB_1RG0LE_0RA1LF_0LG0LF_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RB_1LG0RE_0LA1RF_0RG0RF_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17694_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LC_0RB0LG_1RF1RA_0LE1LD_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RC_0LB0RG_1LF1LA_0RE1RD_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
