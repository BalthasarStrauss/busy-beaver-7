(* SBC7_14601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14601_00 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1RG_1LE0RA_1LF0LD_0LA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1LG_1RE0LA_1RF0RD_0RA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14601_01 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD1RG_1LE0RA_1LF0LD_0LA0LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD1LG_1RE0LA_1RF0RD_0RA0RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14601_02 : ~halts (TM_from_str "1RB0RC_0LA0LF_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14601_03 : ~halts (TM_from_str "1RB0RC_0LA0LF_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14601_04 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0LB_1LE0RF_1LG1LA_0RD1LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0RB_1RE0LF_1RG1RA_0LD1RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14601_05 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_0LA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_0RA0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_14601_06 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LB0LD_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RB0RD_0RG0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14601_07 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LF0LD_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RF0RD_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_14601_08 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD0RG_1LE0RA_1LF0RF_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD0LG_1RE0LA_1RF0LF_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14601_09 : ~halts (TM_from_str "1RB0RC_0LA0LG_0LD1RE_1RE1LF_0RF0LB_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14601_10 : ~halts (TM_from_str "1RB0RC_0LA0LG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14601_11 : ~halts (TM_from_str "1RB0RC_0LA0LG_0RD1RB_1LE1RF_0LF---_1RC1LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [0;1] [1] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14601_12 : ~halts (TM_from_str "1RB0RC_0LA0LG_1LD---_0RE1LB_0RF1RE_1LC1LB_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1RD---_0LE1RB_0LF1LE_1RC1RB_1RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14601_13 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0LD_1LE1RA_0LF0LE_1LB1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0RD_1RE1LA_0RF0RE_1RB1RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14601_14 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RA_1LE0RA_1LF0LE_1LB---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RG_1LD0LA_1RE0LA_1RF0RE_1RB---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.
