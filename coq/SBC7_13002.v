(* SBC7_13002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13002_00 : ~halts (TM_from_str "1RB---_0LB0LC_0RD0RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13002_01 : ~halts (TM_from_str "1RB---_0LB0LC_1RD0RG_0RE1RB_1LF1LA_0LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD0LG_0LE1LB_1RF1RA_0RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13002_02 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LG_1LF0RE_1RD1LA_0RE0LA_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0RG_1RF0LE_1LD1RA_0LE0RA_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13002_03 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0RE_1LF0LE_0RE1RC_1LA1LG_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1LD0LE_1RF0RE_0LE1LC_1RA1RG_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13002_04 : ~halts (TM_from_str "1RB---_0LB1RC_0RD0RB_1LE1LG_1LF1LA_1RC0LD_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_0LD0LB_1RE1RG_1RF1RA_1LC0RD_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13002_05 : ~halts (TM_from_str "1RB---_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13002_06 : ~halts (TM_from_str "1RB---_0LC0LA_0LE0RD_0RE0LB_1RF1LG_0RG0LB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RE0LD_0LE0RB_1LF1RG_0LG0RB_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13002_07 : ~halts (TM_from_str "1RB---_0LC0LA_0LF0LD_0RE1LB_1LC0RG_1RD1LE_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RF0RD_0LE1RB_1RC0LG_1LD1RE_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13002_08 : ~halts (TM_from_str "1RB---_0LC0LA_0LF1LD_1RE0LF_1LB1RC_0LG0RF_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RF1RD_1LE0RF_1RB1LC_0RG0LF_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_13002_09 : ~halts (TM_from_str "1RB---_0LC0LA_0RF0LD_0LE0RD_1RC1LG_1LD0RD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LF0RD_0RE0LD_1LC1RG_1RD0LD_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13002_10 : ~halts (TM_from_str "1RB---_0LC0LA_1RF0LD_1LE1LF_1RD0LB_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LF0RD_1RE1RF_1LD0RB_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13002_11 : ~halts (TM_from_str "1RB---_0LC0LB_1RD0LD_0RE0LG_1RF0RE_1LB1RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13002_12 : ~halts (TM_from_str "1RB---_0LC0LC_0LD0RD_1RE1LG_0RF0LC_1LC1LA_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RA_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13002_13 : ~halts (TM_from_str "1RB---_0LC0LC_0LD0RD_1RE1LG_0RF0LC_1LC1LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13002_14 : ~halts (TM_from_str "1RB---_0LC0LD_0RF1LA_1RF0LE_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_0LF1RA_1LF0RE_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
