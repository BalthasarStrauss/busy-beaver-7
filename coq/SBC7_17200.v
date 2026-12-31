(* SBC7_17200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17200_00 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB0LC_1LE1LG_1RF0LB_1LF0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB0RC_1RE1RG_1LF0RB_1RF0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17200_01 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LC_1LE0LG_1RF0LB_1LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RC_1RE0RG_1LF0RB_1RF0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17200_02 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LC_1LE1LG_1RF0LB_1LF0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RC_1RE1RG_1LF0RB_1RF0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17200_03 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LC_1LE1LG_1RF0LB_1LF0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RC_1RE1RG_1LF0RB_1RF0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17200_04 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RD0LB_0LG0RE_1RF1RC_1RB1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17200_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RB_1LB0RA_1RF1LG_---0RD_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LB_1RB0LA_1LF1RG_---0LD_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17200_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LE0RB_1LB0RA_1RF1LG_---0RD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RD_1RE0LB_1RB0LA_1LF1RG_---0LD_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17200_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE0RB_0LC0RA_1RB0LE_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17200_08 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE0RB_0LC0RA_1RB0LE_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17200_09 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LA0LD_1RA0LE_0RC0LA_0RG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17200_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LA0LD_1RA0LE_1RB0LA_0RG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17200_11 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD0LD_1RA0LG_1RD0RA_0RE---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17200_12 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD0RD_1RE1LB_1RA0LG_0RD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0RD0LD_1LE1RB_1LA0RG_0LD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_17200_13 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD0RD_1RE1LB_1RA0LG_1LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0RD0LD_1LE1RB_1LA0RG_1RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17200_14 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LD0RD_1RE1LB_1RA0LG_1RC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_0RD0LD_1LE1RB_1LA0RG_1LC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
