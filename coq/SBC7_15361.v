(* SBC7_15361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15361_00 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LE0LD_1LC1LG_1LA0RF_1RE1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_0RE0RD_1RC1RG_1RA0LF_1LE1RF_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_15361_01 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RD1RD_0RF0LE_0LA1RC_1LG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15361_02 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RE0LD_0RB1LD_1RG0LF_1RB1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LE_1LE0RD_0LB1RD_1LG0RF_1LB1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15361_03 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RF1LD_1RA1RB_0RF0LB_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15361_04 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RF1LD_1RA1RB_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15361_05 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LD1RD_0RE0LC_1LF0RB_0LA0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RD1LD_0LE0RC_1RF0LB_0RA0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15361_06 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LD1RD_0RE0LC_1LF0RB_0LA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0RD1LD_0LE0RC_1RF0LB_0RA1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15361_07 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RD0RA_1LA0LE_0LD---_1RG1LG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0LD0LA_1RA0RE_0RD---_1LG1RG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15361_08 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RD0RA_1LA0LE_0LD---_1RG1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0LD0LA_1RA0RE_0RD---_1LG1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15361_09 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RD0RA_1LA0LE_0LD---_1RG1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0LD0LA_1RA0RE_0RD---_1LG1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15361_10 : ~halts (TM_from_str "1RB1LB_1LC0RF_0RF1LD_1LE1RF_0LB0LG_1RA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_0LF1RD_1RE1LF_0RB0RG_1LA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [1;0;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10001 d1=10011 d1a=- *)
Lemma sbc7_15361_11 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LC_1LE0LG_1RA0RE_---1RE_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1RD0RC_1RE0RG_1LA0LE_---1LE_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [1;0;0;0;1] [1;0;0;1;1] [0;1;1;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15361_12 : ~halts (TM_from_str "1RB1LB_1LC0RF_1RB0LD_1LE1LB_0RA0LG_0LE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LF_1LB0RD_1RE1RB_0LA0RG_0RE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15361_13 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LD1RD_0RE0LC_1LF0RB_0LA---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RD1LD_0LE0RC_1RF0LB_0RA---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_15361_14 : ~halts (TM_from_str "1RB1LB_1LC0RG_0LF1LD_1RE0LF_---0RD_1LA0LC_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LG_0RF1RD_1LE0RF_---0LD_1RA0RC_1LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.
