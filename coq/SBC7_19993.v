(* SBC7_19993.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19993) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19993_00 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RA_0LG0LE_0LB0LF_1LD---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0001 d1a=001 *)
Lemma sbc7_19993_01 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RF_1LE0LD_0LA0LE_1RG---_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LF_1RE0RD_0RA0RE_1LG---_0LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E A [0] [1] [1;1] [1] [0;0;1;1] [0;0;0;1] [1;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19993_02 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RG_1RF1LE_1RA0LC_---0RA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19993_03 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD0LA_1RE---_0RF0LA_1LD0RA_1RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19993_04 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD0LA_1RE---_0RF1RB_1LB1RF_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19993_05 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD0RA_1LB---_0RC0LF_1LA1LF_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD0LA_1RB---_0LC0RF_1RA1RF_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F B [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19993_06 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_0LG0LE_---1RF_0LF0LC_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19993_07 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19993_08 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RA_0RE0LD_0LC1LB_0RC---_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19993_09 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LE_1LC0RA_---1RA_1LD0LF_0LG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19993_10 : ~halts (TM_from_str "1RB1LG_1RC0RG_0LC0LD_0LE1LD_1RF1RB_0RA---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19993_11 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0RF_1LE0LD_0LA0RE_1LD0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD0LF_1RE0RD_0RA0LE_1RD0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_19993_12 : ~halts (TM_from_str "1RB1LG_1RC0RG_1LD0RF_1LE0LD_0LA0RE_1LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LG_1RD0LF_1RE0RD_0RA0LE_1RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19993_13 : ~halts (TM_from_str "1RB1LG_1RC1LC_0RD0RD_1LE1RB_1LF0LE_0LB0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RC_0LD0LD_1RE1LB_1RF0RE_0RB0RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19993_14 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_---1RE_1LF0RB_0RD0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
