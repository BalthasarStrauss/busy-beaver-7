(* SBC7_13486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13486_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LC_0LC0RE_1RG1LF_0LE---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RC_0RC0LE_1LG1RF_0RE---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13486_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LC_0LC0RE_1RG1LF_0LE---_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RC_0RC0LE_1LG1RF_0RE---_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13486_02 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LG_0LA1RE_0RA0RF_0LE1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RG_0RA1LE_0LA0LF_0RE1LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13486_03 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LG_0LA1RE_0RA0RF_0LE1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RG_0RA1LE_0LA0LF_0RE1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_13486_04 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LG_0LC0RE_1RG1LF_0LE---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RG_0RC0LE_1LG1RF_0RE---_0LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=110100 d1=010100 d1a=01 *)
Lemma sbc7_13486_05 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LG_0LG0LE_1RA0RF_1RE0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RG_0RG0RE_1LA0LF_1LE0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A G B [1] [0] [1;0] [0] [1;1;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13486_06 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LG_1LE0RD_1RF1LA_1RD1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RG_1RE0LD_1LF1RA_1LD1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13486_07 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0RD_0RC1LE_1RC0LF_1RB0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0LD_0LC1RE_1LC0RF_1LB0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13486_08 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0RF_---1LE_1RC0LG_0RC1LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0LF_---1RE_1LC0RG_0LC1RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13486_09 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0RF_---1LE_1RC0LG_0RC1LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0LF_---1RE_1LC0RG_0LC1RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13486_10 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_---0RE_1LF1RE_1LC1RD_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_---0LE_1RF1LE_1RC1LD_0RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13486_11 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_0LA1RE_0LC0RF_1RB1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_0RA1LE_0RC0LF_1LB1LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13486_12 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_0LA1RE_0LE0RF_1RB1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_0RA1LE_0RE0LF_1LB1LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13486_13 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_0LA1RE_0RA0RF_0LE1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_0RA1LE_0LA0LF_0RE1LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=011010 d1=101010 d1a=101 *)
Lemma sbc7_13486_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_0LG0LE_1RA0RF_1RE0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_0RG0RE_1LA0LF_1LE0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E B D [1] [0] [0;1] [0] [0;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;1;0;1;0] 15000%N. Qed.
