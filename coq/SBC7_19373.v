(* SBC7_19373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19373_00 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19373_01 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RD1RA_1LC0RE_1RF0LB_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19373_02 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RD1RA_1LC0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19373_03 : ~halts (TM_from_str "1RB1LB_1LC0LC_1RE0RD_0LA1RE_1LF0RA_1RD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RC_1LE0LD_0RA1LE_1RF0LA_1LD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19373_04 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RE1RB_1RE0RC_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RD_1LE1LB_1LE0LC_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19373_05 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LD0RA_0LE0LA_1RF0LG_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RE_1RD0LA_0RE0RA_1LF0RG_1LG---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19373_06 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LD0RA_1RA0LA_1RF0LG_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RE_1RD0LA_1LA0RA_1LF0RG_1LG---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_19373_07 : ~halts (TM_from_str "1RB1LB_1LC0LE_1LD1LC_0LE0LA_1RF0LG_1RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RE_1RD1RC_0RE0RA_1LF0RG_1LG---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C A [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19373_08 : ~halts (TM_from_str "1RB1LB_1LC0LF_---1LD_1RD1RE_1RA0LA_0LG0RE_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_---1RD_1LD1LE_1LA0RA_0RG0LE_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [1] [1;0;1;0] [1] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19373_09 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LC_0LE1RE_1LA0RF_1RC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0RC_0RE1LE_1RA0LF_1LC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19373_10 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LC_0LE1RE_1LA0RF_1RC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0RC_0RE1LE_1RA0LF_1LC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19373_11 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LC_0LE1RG_1LA---_1RC0LF_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0RC_0RE1LG_1RA---_1LC0RF_0LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19373_12 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0LC_0LE1RG_1LA---_1RC0LG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0RC_0RE1LG_1RA---_1LC0RG_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_19373_13 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0RD_1LB1RE_1LF0RA_1RG0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0LD_1RB1LE_1RF0LA_1LG0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D B [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19373_14 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RG1LD_0LE1RA_0RF0LC_1RC---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LG1RD_0RE1LA_0LF0RC_1LC---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
