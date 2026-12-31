(* SBC7_20120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20120_00 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LF1RD_0RB1LE_0LG0RF_---1LE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_0RF1LD_0LB1RE_0RG0LF_---1RE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20120_01 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LG1RD_0RB1LE_0LF0RD_1LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_0RG1LD_0LB1RE_0RF0LD_1RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20120_02 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LG1RD_0RB1LE_1RA0LF_1LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_0RG1LD_0LB1RE_1LA0RF_1RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20120_03 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LG1RD_0RB1LE_1RD0LF_1LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_0RG1LD_0LB1RE_1LD0RF_1RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20120_04 : ~halts (TM_from_str "1RB1RC_1LC1RD_0LG1RD_0RB1LE_1RG0LF_1LA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LD_0RG1LD_0LB1RE_1LG0RF_1RA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20120_05 : ~halts (TM_from_str "1RB1RC_1LC1RD_0RB1LC_1RE0LE_0RA1LF_0LD0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20120_06 : ~halts (TM_from_str "1RB1RC_1LC1RD_0RD0LD_1RE0LF_0RB0RG_1RB0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20120_07 : ~halts (TM_from_str "1RB1RC_1LC1RD_0RD0LD_1RE0LF_0RB1RG_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20120_08 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20120_09 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20120_10 : ~halts (TM_from_str "1RB1RC_1LC1RD_1LA0LD_0LE0RB_1LC0RF_0RG---_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20120_11 : ~halts (TM_from_str "1RB1RC_1LC1RE_---0LD_1LA1LG_0RF0LD_1RB1RA_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20120_12 : ~halts (TM_from_str "1RB1RC_1LC1RE_---0LD_1LA1LG_0RF1LA_1RB1RA_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20120_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20120_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LD0LC_1LA1LF_0RA0RE_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LE_0RD0RC_1RA1RF_0LA0LE_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
