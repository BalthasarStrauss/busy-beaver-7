(* SBC7_13141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13141_00 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1RF_0LE0RA_1LC1LC_0RG1LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13141_01 : ~halts (TM_from_str "1RB---_1LB0RC_0LF0RD_0LE0LA_1RF1LC_0RG0LD_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_0RF0LD_0RE0RA_1LF1RC_0LG0RD_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13141_02 : ~halts (TM_from_str "1RB---_1LB0RC_1LB1LD_0LE0RD_1RF1LG_1RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RB1RD_0RE0LD_1LF1RG_1LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_13141_03 : ~halts (TM_from_str "1RB---_1LB0RC_1RB1RD_1LE0RF_0LF0LE_1RA0LG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13141_04 : ~halts (TM_from_str "1RB---_1LB1RC_0LD0RC_1LE0RF_0RF1LC_1RG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_0RD0LC_1RE0LF_0LF1RC_1LG0RF_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13141_05 : ~halts (TM_from_str "1RB---_1LB1RC_1RG0RD_1RE0LF_1RF0RA_1LD1LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13141_06 : ~halts (TM_from_str "1RB---_1LB1RC_1RG1RD_0LE0LF_1RC0LF_1LD0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13141_07 : ~halts (TM_from_str "1RB---_1LC---_1RF0LD_0LE0RG_0RC0LB_1LE0RG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC---_1LF0RD_0RE0LG_0LC0RB_1RE0LG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13141_08 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13141_09 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13141_10 : ~halts (TM_from_str "1RB---_1LC0LA_0LD0RC_1RE1LF_0RB0LC_1LG0LE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD0LC_1LE1RF_0LB0RC_1RG0RE_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13141_11 : ~halts (TM_from_str "1RB---_1LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG1LC_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG1RC_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13141_12 : ~halts (TM_from_str "1RB---_1LC0LC_0RE0LD_1RC1LE_0LG0RF_0LD1LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LE0RD_1LC1RE_0RG0LF_0RD1RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13141_13 : ~halts (TM_from_str "1RB---_1LC0LC_0RE1LD_0LE0RB_1LF0RG_0LB0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LE1RD_0RE0LB_1RF0LG_0RB0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13141_14 : ~halts (TM_from_str "1RB---_1LC0LC_0RF1LD_0LE0LB_1LF0RG_1LG0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0LF1RD_0RE0RB_1RF0LG_1RG0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
