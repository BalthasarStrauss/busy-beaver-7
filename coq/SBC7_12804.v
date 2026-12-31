(* SBC7_12804.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12804) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12804_00 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LG0LC_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RG0RC_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F A [1] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12804_01 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE0RE_0LB1LA_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE0LE_0RB1RA_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12804_02 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LG_1LE1LA_0LB0RE_0LC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RG_1RE1RA_0RB0LE_0RC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12804_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RA_1LE0RE_0LB0RB_0LG0RB_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LA_1RE0LE_0RB0LB_0RG0LB_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12804_04 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LG_1LE1LG_0LA0LB_0LC0LE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RG_1RE1RG_0RA0RB_0RC0RE_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_12804_05 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RE_1LE0RA_1LF1RG_1LG0LF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0LD0LE_1RE0LA_1RF1LG_1RG0RF_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E F [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12804_06 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RD_0RF0LE_1RA1LD_1RC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12804_07 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0LF_1LE1LF_0LA0RD_0LB0RF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_1LD0RF_1RE1RF_0RA0LD_0RB0LF_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12804_08 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RG_0LE0LE_0LC1LF_1RB1LC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12804_09 : ~halts (TM_from_str "1RB---_1RC1RB_0RD0RA_1RE0LF_1RF0RD_1LG1RB_0LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_12804_10 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LG_1LG0RE_0LA0RF_1RD0RA_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RG_1RG0LE_0RA0LF_1LD0LA_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12804_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1LE0LE_1LF1LC_1LA0LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1RE0RE_1RF1RC_1RA0RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12804_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_0LE1LD_1RA1LD_0RB0RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12804_13 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RE_1RG0LE_1LD0RF_1RE1RC_1LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12804_14 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LE1RC_0LF0RC_0RG0LD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
