(* SBC7_19171.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19171) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19171_00 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LD0LE_1RF1LE_0RG0LC_0RA---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19171_01 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LD0LE_1RF1LE_0RG0LC_0RA---_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19171_02 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LD0LF_1RF1LE_1RF0LC_0RA0LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_19171_03 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LB0RG_0LE1LE_1RE0LF_1LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [1;0;0] [1] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19171_04 : ~halts (TM_from_str "1RB0RF_1RC1RD_1RD0LC_1LE1RG_1LC1RF_---0RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19171_05 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0LF_1RF1LE_1RF0LC_0RA0LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_19171_06 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0RF_0LF0LE_1RF0LF_1RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_19171_07 : ~halts (TM_from_str "1RB0RF_1RC1RE_0LD0RF_0LF0LE_1RF0RC_1RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19171_08 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD0RF_1LA0LC_1LF0RB_0RG1LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_19171_09 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD---_1LG0LE_1LF1LF_1RA0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD---_1RG0RE_1RF1RF_1LA0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19171_10 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LA_0LE1LD_0LF0LC_1RA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0RA_0RE1RD_0RF0RC_1LA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat B E D [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19171_11 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LA_0LE1LD_1LF0LC_1RA1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0RA_0RE1RD_1RF0RC_1LA1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19171_12 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0LC_1LE1RG_1LC1RF_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19171_13 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0LC_1LE1RG_1LC1RF_0LC0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19171_14 : ~halts (TM_from_str "1RB0RF_1RC1RF_0RD1LE_1LE1RB_0LB0RA_0LG---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
