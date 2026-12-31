(* SBC7_12912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_00 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0RB_0LE0RD_1RF1LG_1RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE0LB_0RE0LD_1LF1RG_1LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_01 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0RD_1RF0RB_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE0LD_1LF0LB_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_02 : ~halts (TM_from_str "1RB---_1LC1LD_0LE1LD_0RD0RC_1RF1LG_0RB0LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE1RD_0LD0LC_1LF1RG_0LB0RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_03 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1LA_0LE0RD_1RF1LC_0RG0LD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF1RA_0RE0LD_1LF1RC_0LG0RD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_04 : ~halts (TM_from_str "1RB---_1LC1LD_0LF1LA_0RE0RB_0LG0RC_1RG1LE_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RF1RA_0LE0LB_0RG0LC_1LG1RE_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_05 : ~halts (TM_from_str "1RB---_1LC1LD_0LG1RD_0LA0RE_0LF1RB_0RB0LC_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RG1LD_0RA0LE_0RF1LB_0LB0RC_0LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_06 : ~halts (TM_from_str "1RB---_1LC1LD_1LA0RD_0LG1RE_1LF1LC_0LB1RC_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RA0LD_0RG1LE_1RF1RC_0RB1LC_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_07 : ~halts (TM_from_str "1RB---_1LC1LD_1RC1RD_0LG0RE_1LF0RF_0LB0RA_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1LC1LD_0RG0LE_1RF0LF_0RB0LA_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_08 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_0LB0RA_1LD0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12912_09 : ~halts (TM_from_str "1RB---_1LC1LD_1RE0LD_1LC1RF_0LD0RA_0RC0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12912_10 : ~halts (TM_from_str "1RB---_1LC1LE_0LA0LD_1LE1LE_0LF0RE_1RA0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RA0RD_1RE1RE_0RF0LE_1LA0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100111 d1=101001 d1a=1 *)
Lemma sbc7_12912_11 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LB_1RA1RE_0RC1RF_0RD0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [1;0;0] [1] [1;0;0;1;1;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12912_12 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_0RB1RG_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_0LB1LG_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12912_13 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1RA1LE_0LF0RE_1RA0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1LA1RE_0RF0LE_1LA0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12912_14 : ~halts (TM_from_str "1RB---_1LC1LE_0RF0LD_1RA1LF_0LD0RE_0LG0LA_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LF0RD_1LA1RF_0RD0LE_0RG0RA_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
