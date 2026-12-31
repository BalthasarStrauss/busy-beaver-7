(* SBC7_16328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16328_00 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD---_1LA0LF_0RF0RF_0LA0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD---_1RA0RF_0LF0LF_0RA0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16328_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD---_1LA0LF_1RA0RF_0LA0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD---_1RA0RF_1LA0LF_0RA0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16328_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LF_1LA0LB_1LB0LA_---1LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD1RF_1RA0RB_1RB0RA_---1RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16328_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1LF_1LE1RE_0RC0LA_0RB0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16328_04 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD1RE_0LA0RA_1RF1LE_---0LG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16328_05 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD1LC_1LB0RC_0LD0LF_0RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD1RC_1RB0LC_0RD0RF_0LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16328_06 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD1LC_1LB0RC_0LD0LF_1LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD1RC_1RB0LC_0RD0RF_1RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16328_07 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD1LC_1LB0RC_0LD0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD1RC_1RB0LC_0RD0RF_1RB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16328_08 : ~halts (TM_from_str "1RB1LE_1RC1LB_0RD0LA_1LA1RF_1RF0LB_1LC0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_0LD0RA_1RA1LF_1LF0RB_1RC0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B B [0] [1] [0;1] [1] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16328_09 : ~halts (TM_from_str "1RB1LE_1RC1LB_1RD0LE_1LC1LA_0LB0RF_0LD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RB_1LD0RE_1RC1RA_0RB0LF_0RD1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16328_10 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RE_---1RC_1LF1RB_0LG0LF_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LE_---1LC_1RF1LB_0RG0RF_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16328_11 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD1LG_---0LA_0LF0LB_0RA0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD1RG_---0RA_0RF0RB_0LA0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16328_12 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD1LG_---0LA_0LF1LB_0RA0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD1RG_---0RA_0RF1RB_0LA0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16328_13 : ~halts (TM_from_str "1RB1LE_1RC1LC_1RD0RE_0LC---_1LF1RB_1LG0LF_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RC_1LD0LE_0RC---_1RF1LB_1RG0RF_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16328_14 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RG_0LA1LE_1RF1LE_---0RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
