(* SBC7_20347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20347_00 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1LD_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_20347_01 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RD_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_20347_02 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20347_03 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RG_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20347_04 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RA1RG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20347_05 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_0RE1LC_1RC1RG_1RA1LF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20347_06 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_1LE0RC_1LC1LB_1LC0RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF0RD_1RE0LC_1RC1RB_1RC0LA_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20347_07 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_1LE0RC_1LC1LB_1LC0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF0RD_1RE0LC_1RC1RB_1RC0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20347_08 : ~halts (TM_from_str "1RB1RG_0LC---_1RF0LD_1LE1RG_1LC1LB_1LC0RA_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LF0RD_1RE1LG_1RC1RB_1RC0LA_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20347_09 : ~halts (TM_from_str "1RB1RG_0LC---_1RF1RD_1LC1LE_0RA0LD_1RG0RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20347_10 : ~halts (TM_from_str "1RB1RG_0LC---_1RG1LD_1LE0LE_0LF0RA_0RC0LA_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LG1RD_1RE0RE_0RF0LA_0LC0RA_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20347_11 : ~halts (TM_from_str "1RB1RG_0LC0LA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20347_12 : ~halts (TM_from_str "1RB1RG_0LC0LC_1LD1LB_1RE0RF_1LB1RF_0RA0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20347_13 : ~halts (TM_from_str "1RB1RG_0LC0LD_---1RD_1LE1RE_0RA0LF_1LG1LA_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RD_---1LD_1RE1LE_0LA0RF_1RG1RA_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20347_14 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LG1LD_0RE0LB_1RA0RF_0RE1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.
