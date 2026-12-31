(* SBC7_13750.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13750) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13750_00 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_0RC0LB_0RG1RF_0RG---_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13750_01 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_0RC0LB_1RC1RF_0RG---_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13750_02 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RG_0RC0LB_0RF1RE_0LB1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13750_03 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1LE_1RB0LB_1RC0RF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13750_04 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1LE_1RB0LB_1RC0RF_0RG1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13750_05 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1LE_1RE0LB_1RC0RF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13750_06 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LC1RD_1LG1LB_---1LF_0LA0RF_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RC1LD_1RG1RB_---1RF_0RA0LF_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13750_07 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RF_0RC0LB_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_13750_08 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RA_1LG0RB_1LF1LD_0LD1LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LA_1RG0LB_1RF1RD_0RD1RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13750_09 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD---_1LA1RE_0LF1RC_0LC1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1LD---_1RA1LE_0RF1LC_0RC1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13750_10 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD---_1LA1RE_0LF1RC_0LC1LG_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1LD---_1RA1LE_0RF1LC_0RC1RG_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13750_11 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0LG_1LB0RF_0LA1RD_1RG0RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13750_12 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0LG_1LB0RF_0LA1RD_1RG0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13750_13 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0LG_1LB0RG_1LF1RD_0RA---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13750_14 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RF1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
