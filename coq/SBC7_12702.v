(* SBC7_12702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12702_00 : ~halts (TM_from_str "1RB---_0LB0LC_0LD0RD_1RE1LG_0RF1RB_1LC1RE_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_0RD0LD_1LE1RG_0LF1LB_1RC1LE_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12702_01 : ~halts (TM_from_str "1RB---_0LB0LC_0LD1LF_0LE0RF_0RF1LA_1RG0LD_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_0RD1RF_0RE0LF_0LF1RA_1LG0RD_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12702_02 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LE_0RE0LG_0LF1LC_1RG0LA_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RE_0LE0RG_0RF1RC_1LG0RA_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12702_03 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1LG_0RE0LA_1LF0RF_0LC1LD_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1RG_0LE0RA_1RF0LF_0RC1RD_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12702_04 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0LB_0RE0RB_1RA1LF_1RG0RG_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12702_05 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LG_1LF0RE_1RD1LA_0RE0LA_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RG_1RF0LE_1LD1RA_0LE0RA_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12702_06 : ~halts (TM_from_str "1RB---_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12702_07 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RD_1RC1LG_1LD0RD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LD_1LC1RG_1RD0LD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12702_08 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RD_1RC1LG_1LD0RD_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LD_1LC1RG_1RD0LD_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12702_09 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RE_1RC1LG_1LD1LE_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LE_1LC1RG_1RD1RE_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12702_10 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RE_1RC1LG_1LD1RC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LE_1LC1RG_1RD1LC_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12702_11 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RE_1RC1LG_1LD1RC_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LE_1LC1RG_1RD1LC_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12702_12 : ~halts (TM_from_str "1RB---_0LC0LA_1RF0LD_0LE0RC_0RC1LB_0RG1RD_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF0RD_0RE0LC_0LC1RB_0LG1LD_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12702_13 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0LD_0RE1RF_1LB1RG_0RE0RD_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12702_14 : ~halts (TM_from_str "1RB---_0LC0LD_0RF0LD_0LE0RE_1RC1LG_1LD1LA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF0RD_0RE0LE_1LC1RG_1RD1RA_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
