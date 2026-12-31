(* SBC7_19546.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19546) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19546_00 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0LG_1LE0RE_0LB0RF_0LB1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD0RG_1RE0LE_0RB0LF_0RB1LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19546_01 : ~halts (TM_from_str "1RB1LC_1RC1LD_1LD1RE_0LA1LC_1RF0LB_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19546_02 : ~halts (TM_from_str "1RB1LC_1RC1LE_0RD---_1LE1RF_0LB0LC_0RG0LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19546_03 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD---_1LE0RE_0LB1LG_0LG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD---_1RE0LE_0RB1RG_0RG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19546_04 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0LG_1LE0RE_0LB1RC_0LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0RG_1RE0LE_0RB1LC_0RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19546_05 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD1RE_1RC0RA_1RF0RC_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19546_06 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_---0LE_1LF1LF_0LA0LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_---0RE_1RF1RF_0RA0RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19546_07 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19546_08 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_0LA0LE_1LF1RD_---0LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_0RA0RE_1RF1LD_---0RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19546_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19546_10 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19546_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_1RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_19546_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RC_1LA1LE_0RG0LF_0LC---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD0LC_1RA1RE_0LG0RF_0RC---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19546_13 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RC_1LF1LE_1LD0RA_1LA1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD0LC_1RF1RE_1RD0LA_1RA1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_19546_14 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0RC_1LA1LE_0LC0LE_0RG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD0LC_1RA1RE_0RC0RE_0LG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.
