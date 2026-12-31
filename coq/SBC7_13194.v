(* SBC7_13194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_00 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RE_0LE---_0RF0LB_0LA0RB_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111101 d1a=- *)
Lemma sbc7_13194_01 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RE_0LE0LA_1LF0RB_1LG1LE_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LE_0RE0RA_1RF0LB_1RG1RE_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13194_02 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RD_0RE1RB_0RF0LB_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13194_03 : ~halts (TM_from_str "1RB---_1LB0LC_0LD1RD_1RE0LE_0RF0LG_1RB0RF_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_04 : ~halts (TM_from_str "1RB---_1LB0LC_1RD1LG_1RE0LF_1LB1LF_0LC0RF_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1LD1RG_1LE0RF_1RB1RF_0RC0LF_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_13194_05 : ~halts (TM_from_str "1RB---_1LB0RC_0RD1LA_1RE1RF_0LF0RA_1LG1LC_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_06 : ~halts (TM_from_str "1RB---_1LB0RC_0RE0LD_1RE0LG_1LF0RA_0RD0LG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_07 : ~halts (TM_from_str "1RB---_1LB0RC_1LD0RD_0LE1LF_1RF1LG_0RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_08 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_1RE0LE_0RF1LC_1LA1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_09 : ~halts (TM_from_str "1RB---_1LB1LC_0LD0RE_1RE0LE_0RF1LC_1LD1RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13194_10 : ~halts (TM_from_str "1RB---_1LC0LA_0LD1RC_0LA1LE_0LG0RF_0LC1RG_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD1LC_0RA1RE_0RG0LF_0RC1LG_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_11 : ~halts (TM_from_str "1RB---_1LC0LA_0LD1RD_1LG1LE_0LF1RF_0RB0LC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_0RD1LD_1RG1RE_0RF1LF_0LB0RC_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13194_12 : ~halts (TM_from_str "1RB---_1LC0LA_1LE0LD_0LE1RF_1RF0LB_0RG1LC_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RE0RD_0RE1LF_1LF0RB_0LG1RC_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13194_13 : ~halts (TM_from_str "1RB---_1LC0LA_1LF1RD_1LB0LE_1RF0LD_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1RF1LD_1RB0RE_1LF0RD_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D A [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13194_14 : ~halts (TM_from_str "1RB---_1LC0LB_1LE1RD_1RA0RC_1LF1LG_0LD0LG_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
