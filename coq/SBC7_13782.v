(* SBC7_13782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13782_00 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_1LA0RC_---1LF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13782_01 : ~halts (TM_from_str "1RB0LD_1RC1LC_0LD0RA_1LE1RD_1RF0LA_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13782_02 : ~halts (TM_from_str "1RB0LD_1RC1LC_0LD0RA_1LE1RD_1RF0LA_1RC1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13782_03 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0LG_1RF1LE_0RF---_0RA0LC_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13782_04 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD0RA_0RA1LE_1LF1RA_0LC0LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD0LA_0LA1RE_1RF1LA_0RC0RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [1] [1] [1;0;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13782_05 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD0RC_0LE0RB_1LF1LG_1RD1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD0LC_0RE0LB_1RF1RG_1LD1LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13782_06 : ~halts (TM_from_str "1RB0LD_1RC1LC_1RD1RD_0LA1RE_1LA1RF_0RA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13782_07 : ~halts (TM_from_str "1RB0LD_1RC1LD_0LD0RA_1LG0RE_1LF0RF_0LA---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13782_08 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD---_1LE0RF_0LB0LC_0LB1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD---_1RE0LF_0RB0RC_0RB1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13782_09 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD1LA_1LE0RF_0LB0LG_0LB1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD1RA_1RE0LF_0RB0RG_0RB1LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13782_10 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD1LA_1LE0RF_0LB0LG_1RD1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD1RA_1RE0LF_0RB0RG_1LD1LC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13782_11 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD1LA_1LE0RF_0LB1LG_0LB1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD1RA_1RE0LF_0RB1RG_0RB1LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13782_12 : ~halts (TM_from_str "1RB0LD_1RC1LD_0RD1LA_1LE0RF_0RE1LF_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_0LD1RA_1RE0LF_0LE1RF_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13782_13 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LC1LA_0RE1LG_0RB0LF_1RE---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RD_1RC1RA_0LE1RG_0LB0RF_1LE---_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13782_14 : ~halts (TM_from_str "1RB0LD_1RC1LD_1RD---_0LA0RE_1LF0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
