(* SBC7_12763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12763_00 : ~halts (TM_from_str "1RB---_0LC0LD_1LG1RD_0LE1LF_0LG0RF_1RC0LE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1RG1LD_0RE1RF_0RG0LF_1LC0RE_0LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12763_01 : ~halts (TM_from_str "1RB---_0LC0LD_1RD1LA_0LG1LE_1RF0LG_1LC1RD_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LD1RA_0RG1RE_1LF0RG_1RC1LD_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12763_02 : ~halts (TM_from_str "1RB---_0LC0LD_1RF1LA_0RE0LE_1RF1LG_0RG1LD_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RD_1LF1RA_0LE0RE_1LF1RG_0LG1RD_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_12763_03 : ~halts (TM_from_str "1RB---_0LC0LG_0LF0RD_0RE0RB_1LC1RA_1LD0RE_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0RF0LD_0LE0LB_1RC1LA_1RD0LE_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B F [1] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12763_04 : ~halts (TM_from_str "1RB---_0LC0LG_0RD1RC_1LE1LA_0LF0RB_1RB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LD1LC_1RE1RA_0RF0LB_1LB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12763_05 : ~halts (TM_from_str "1RB---_0LC0LG_0RD1RC_1LE1LA_0LF0RB_1RC1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_0LD1LC_1RE1RA_0RF0LB_1LC1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_12763_06 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_0RE1LB_1RF0RB_1LD1RA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_0LE1RB_1LF0LB_1RD1LA_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B B E [1] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12763_07 : ~halts (TM_from_str "1RB---_0LC0LG_1LE0RD_1RC1LD_0LA1LF_1RE1LB_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RG_1RE0LD_1LC1RD_0RA1RF_1LE1RB_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12763_08 : ~halts (TM_from_str "1RB---_0LC0LG_1RD1LB_0RE0RD_1RF1RC_1RG1LC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12763_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RF0RD_0LE0RF_1LB1RC_0RE1LG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12763_10 : ~halts (TM_from_str "1RB---_0LC0RA_1RF0LD_1LE1LF_1RD0LB_1LC0RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1LF0RD_1RE1RF_1LD0RB_1RC0LG_1LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12763_11 : ~halts (TM_from_str "1RB---_0LC0RA_1RG0LD_1LE1LG_0RF0LB_1RG1RC_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LA_1LG0RD_1RE1RG_0LF0RB_1LG1LC_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12763_12 : ~halts (TM_from_str "1RB---_0LC0RB_0RE0LD_1LE1LA_0RF0LB_1LG1RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LE0RD_1RE1RA_0LF0RB_1RG1LG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12763_13 : ~halts (TM_from_str "1RB---_0LC0RB_1RE0LD_0RB1LG_1RF0LA_1LC1LB_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE0RD_0LB1RG_1LF0RA_1RC1RB_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12763_14 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1LD_0LE1LG_0RF0LB_1LB1LC_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_1LE1RD_0RE1RG_0LF0RB_1RB1RC_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
