(* SBC7_16351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16351_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LA0RD_1LA0LB_1LC0RC_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0RA0LD_1RA0RB_1RC0LC_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16351_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LA0RD_1LA0RG_1RD---_0RG1RD_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16351_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LA0RD_1RE0LC_1LF1RB_0RF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0RA0LD_1LE0RC_1RF1LB_0LF0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16351_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_0LD0LC_1LA1RB_0RF0RD_1LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0RD0RC_1RA1LB_0LF0LD_1RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16351_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RA1RD_1LE1RC_1RA0LD_0LE1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16351_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RD1RC_1LE0RE_0LA0RC_0LG---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_0LD1LC_1RE0LE_0RA0LC_0RG---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16351_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RF0RD_1LA---_1LF1RC_0LA0RG_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16351_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RG0LD_1LA0RC_1RD---_0RC1RD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16351_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_0RG0LD_1LA0RC_1RD---_0RC1RD_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16351_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LB1RF_1RC---_0RG1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16351_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LB1RF_1RC---_0RG1RC_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16351_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LB0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RB0LG_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16351_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LD1RG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RD1LG_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_16351_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC0RD_0RF---_1LB1RG_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC0LD_0LF---_1RB1LG_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16351_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC1RF_1RC---_0RG1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
