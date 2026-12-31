(* SBC7_14093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14093_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LD---_0RG0LA_1LF1LA_1RF1RA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14093_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0LC_1LE1RG_0LB0RF_0RC1LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14093_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0LD_1LE1RG_0LB0RF_0RC1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14093_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LE0RG_0LB0RF_0RC0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14093_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RD_1RF1LA_1LB0LE_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14093_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RD_1RF1LE_1LB0LE_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14093_06 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RF_0RC1LA_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14093_07 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RF_0RC1LE_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14093_08 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1LA_0RF0RC_0RA1LF_0LG0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1111 d1a=11 *)
Lemma sbc7_14093_09 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LC1LD_0RG0LE_1LF0RA_1LA0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RC1RD_0LG0RE_1RF0LA_1RA0RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14093_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RA_1RF0LA_1LD1LA_1RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14093_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RB_0LF1LA_1LD1LE_1LG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LB_0RF1RA_1RD1RE_1RG0LB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14093_12 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC1RA_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14093_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1LG_0LF0LA_1LD---_1LB1LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD1RG_0RF0RA_1RD---_1RB1RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14093_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1LG_0LF0LA_1RD---_1LB1LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD1RG_0RF0RA_1LD---_1RB1RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.
