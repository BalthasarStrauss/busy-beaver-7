(* SBC7_12652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12652_00 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RE_0RE0LF_1LB0RF_1LG0LA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0RD1LE_0LE0RF_1RB0LF_1RG0RA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12652_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RA_0LE1LD_0RA0LF_1LG0LD_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LA_0RE1RD_0LA0RF_1RG0RD_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12652_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_0LE1RB_0RF1LC_0LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_0RE1LB_0LF1RC_0RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12652_03 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RD_1LE0LG_0RG0RB_1LC0LD_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LD_1RE0RG_0LG0LB_1RC0RD_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12652_04 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1LA_0LE0LD_1RB1LF_1LG0RE_1LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1RA_0RE0RD_1LB1RF_1RG0LE_1RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12652_05 : ~halts (TM_from_str "1RB---_0RC0LF_1LD1RC_0RE0RF_0LB1LF_0LG0LA_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD1LC_0LE0LF_0RB1RF_0RG0RA_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12652_06 : ~halts (TM_from_str "1RB---_0RC0LG_0LD0LG_0RE0RA_1RF0RC_1LC1RD_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12652_07 : ~halts (TM_from_str "1RB---_0RC0LG_0LD1RE_1RE1LF_0RF0LB_1LC1LA_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0RD1LE_1LE1RF_0LF0RB_1RC1RA_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_12652_08 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LG_1RE0LF_1LD0LC_1LE0RB_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D B [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12652_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_1RB1LC_0LE1LA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_1LB1RC_0RE1RA_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12652_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1LA_0LE0RB_0RF1LC_0LA1LB_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1RA_0RE0LB_0LF1RC_0RA1RB_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12652_11 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_1RE0RC_1LF0LC_1RC0LG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12652_12 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0LG_1LD1RE_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0LD0RG_1RD1LE_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_12652_13 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LC_0LE1RD_1RG1LF_0LG1RF_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12652_14 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LE_0LC1RF_1LC1RE_1RF0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
