(* SBC7_12673.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12673) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12673_00 : ~halts (TM_from_str "1RB---_1LC1LE_0LE0LD_1LA1RG_0LF0RE_1RA0LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0RE0RD_1RA1LG_0RF0LE_1LA0RG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12673_01 : ~halts (TM_from_str "1RB---_1LC1LE_0RB0LD_1RA1LF_0LD0RE_0LG1LA_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_0LB0RD_1LA1RF_0RD0LE_0RG1RA_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12673_02 : ~halts (TM_from_str "1RB---_1LC1LE_0RG0LD_1RA1LF_0RF0RB_0LD1RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12673_03 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LD_1LA1LG_0RD0RF_0RB1RF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RE_1RD0RD_1RA1RG_0LD0LF_0LB1LF_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12673_04 : ~halts (TM_from_str "1RB---_1LC1LE_1RF0LD_1RE0LD_0RF0RG_0LB1RA_0LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12673_05 : ~halts (TM_from_str "1RB---_1LC1LF_---0LD_1RE0LE_1RB0LF_1RB0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12673_06 : ~halts (TM_from_str "1RB---_1LC1LF_0LD0LB_0LE0RF_1RA0LG_0LE0RD_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RD0RB_0RE0LF_1LA0RG_0RE0LD_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12673_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LE0RD_0RB0LB_1RD1LC_0RF1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12673_08 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0LD_0LE1LF_1RA0LG_0LE0RF_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0RD_0RE1RF_1LA0RG_0RE0LF_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12673_09 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0LD_0RD1RE_0LB1LA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0RD_0LD1LE_0RB1RA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12673_10 : ~halts (TM_from_str "1RB---_1LC1LF_0LF0LD_1RE1RE_0LB1LA_0LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0RF0RD_1LE1LE_0RB1RA_0RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B G B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12673_11 : ~halts (TM_from_str "1RB---_1LC1LF_0RB0LD_0LE1RC_1RA1LG_0LE0RF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_0LB0RD_0RE1LC_1LA1RG_0RE0LF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12673_12 : ~halts (TM_from_str "1RB---_1LC1LF_0RD0LD_1RE0LE_1RB0LF_0RB0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12673_13 : ~halts (TM_from_str "1RB---_1LC1LF_1LD0LD_0RE1LF_0RB1RE_0LG0LC_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RD0RD_0LE1RF_0LB1LE_0RG0RC_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12673_14 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0LD_0LE1RF_1RA0LF_0LB1LA_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0RD_0RE1LF_1LA0RF_0RB1RA_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
