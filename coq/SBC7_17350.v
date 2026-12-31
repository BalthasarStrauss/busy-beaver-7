(* SBC7_17350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17350_00 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD---_1RE1RD_0LB1LF_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17350_01 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD0LD_1LE1LF_0LB0RC_0RA---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17350_02 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD0LD_1LE1RF_0LB0RC_0RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17350_03 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD0LD_1LE1RF_0LB0RC_0RA0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17350_04 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LC_0LE1LE_0RF0RC_1LG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17350_05 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0LC_0LE1LE_1RF0RC_1RG---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_17350_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_0LE0RD_0LF0RE_1LB0LF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LA_0RE0LD_0RF0LE_1RB0RF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_17350_07 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_0LE0RD_0LF0RE_1LB0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LA_0RE0LD_0RF0LE_1RB0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_17350_08 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1LB_0RF1LC_0LB0LG_---0RA_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1RB_0LF1RC_0RB0RG_---0LA_1LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17350_09 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0LA_1LB0LG_0LF0LB_0LD---_0RG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD0RA_1RB0RG_0RF0RB_0RD---_0LG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17350_10 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0LC_1LB---_0RF1RC_0RA0LG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_17350_11 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD1RF_1LB0RA_1LE0LF_0LD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD1LF_1RB0LA_1RE0RF_0RD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E A [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17350_12 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD---_1LE0RE_0LB1LC_1LA1LD_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD---_1RE0LE_0RB1RC_1RA1RD_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17350_13 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LE_1LE0RE_0LB1LA_0LC0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RE_1RE0LE_0RB1RA_0RC0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17350_14 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LE_1LE0RE_0LB1LG_0LC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RE_1RE0LE_0RB1RG_0RC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
