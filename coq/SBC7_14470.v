(* SBC7_14470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14470_00 : ~halts (TM_from_str "1RB0RA_0RC0LE_0RD0LA_1LE1RB_0LF0LC_1LG---_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14470_01 : ~halts (TM_from_str "1RB0RA_0RC0LE_0RD0LA_1LE1RB_0LF0LG_1LG---_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14470_02 : ~halts (TM_from_str "1RB0RA_0RC0LE_0RD0LA_1LE1RB_0LF1LE_1LG---_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14470_03 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LC1LD_0LA0LF_---1RA_1LG0LC_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RC1RD_0RA0RF_---1LA_1RG0RC_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14470_04 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LC1LD_0LA0LF_---1RA_1LG0LG_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1RC1RD_0RA0RF_---1LA_1RG0RG_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14470_05 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD---_1LB0RG_0LF0RB_1RB0LB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_14470_06 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD0LA_0LB1LD_1LF---_1RA0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD0RA_0RB1RD_1RF---_1LA0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14470_07 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD0LA_1LB0LA_1LF0LC_0LG1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14470_08 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD0LA_1LB0LA_1LF0LG_0LB1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14470_09 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD0LA_1LB0LA_1LF1LG_0LB1LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14470_10 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1LA_1LB1LE_1LF0LA_1LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1RA_1RB1RE_1RF0RA_1RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14470_11 : ~halts (TM_from_str "1RB0RA_0RC0LF_0RD0LA_1LE1RB_0LF---_1LG1LE_0LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14470_12 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RD_0LE0LG_0RF1LC_0LA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LD_0RE0RG_0LF1RC_0RA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_14470_13 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RG_1LE0LC_1RF0LD_0LA0RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LG_1RE0RC_1LF0RD_0RA0LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14470_14 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RB_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
