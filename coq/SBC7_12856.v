(* SBC7_12856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12856_00 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_0RB0LD_1RF1RD_---0RB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12856_01 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LC_1RF0LE_0RA0LC_1RB0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12856_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LE1LC_1RA0RF_0RB0LD_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12856_03 : ~halts (TM_from_str "1RB---_1RC0LC_0LD1LE_0LG0RE_1RF0LD_1LG1RC_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD1RE_0RG0LE_1LF0RD_1RG1LC_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12856_04 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_1RF0LE_1LD1RC_1RA0RB_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_12856_05 : ~halts (TM_from_str "1RB---_1RC0LD_0LB1LE_1RA1LC_1LF0RF_0RG1RE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [1] [1;0;0] [1] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12856_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1LG_0LE0LE_0RG1LF_0LB1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1RG_0RE0RE_0LG1RF_0RB1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12856_07 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0LE_1LE0RD_0LF0RA_1RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0RD0RE_1RE0LD_0RF0LA_1LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12856_08 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LE_1LE1LF_0LF0RB_1RC1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RE_1RE1RF_0RF0LB_1LC1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12856_09 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RG_1LE0RG_0LB1LF_1LD0RD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LG_1RE0LG_0RB1RF_1RD0LD_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D B D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12856_10 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RA_1LE1RG_0LB0RF_0RD1RE_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12856_11 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1LC1RE_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1RC1LE_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12856_12 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RF_1RE0RA_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LF_1LE0LA_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12856_13 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1LA_1RE0LG_1LC1RF_0LG1LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD1RA_1LE0RG_1RC1LF_0RG1RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12856_14 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RF_1RE1LE_1LB0LG_1LE0RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0LD1LF_1LE1RE_1RB0RG_1RE0LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
