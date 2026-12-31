(* SBC7_14014.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14014) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14014_00 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LD0RD_1RA0RB_0RA0LD_1RD0LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14014_01 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RA0LD_1RE0LA_1RB0RG_1RC0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14014_02 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14014_03 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RE0LD_1RE0LA_1RB1LF_---0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14014_04 : ~halts (TM_from_str "1RB0LE_1LC0LG_---1RD_0RA0RE_1RF1RD_1LB1LD_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14014_05 : ~halts (TM_from_str "1RB0LE_1LC0LG_0RA1RD_---0RE_1RF1RC_1LB1LD_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_14014_06 : ~halts (TM_from_str "1RB0LE_1LC0LG_1LG1RD_---0RE_0LF1RF_0RB0RA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1RG1LD_---0LE_0RF1LF_0LB0LA_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14014_07 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RD1LD_0RA0RF_1LB---_0LD0RF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LD1RD_0LA0LF_1RB---_0RD0LF_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14014_08 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1LD_0RA0RF_1LB---_0LD0RF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF1RD_0LA0LF_1RB---_0RD0LF_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14014_09 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1LD_0RA1RB_1LB---_1LA0RF_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF1RD_0LA1LB_1RB---_1RA0LF_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14014_10 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1RD_---1LA_1LB0RC_1RB0RF_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF1LD_---1RA_1RB0LC_1LB0LF_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14014_11 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1RD_0LF1LA_1LB0RC_1LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF1LD_0RF1RA_1RB0LC_1RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14014_12 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1RD_0LF1LA_1LB1RD_1LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF1LD_0RF1RA_1RB1LD_1RA0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_14014_13 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF1RD_0LF1LA_1LD---_1LB0RC_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF1LD_0RF1RA_1RD---_1RB0LC_1RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14014_14 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LA0LD_1LE0RG_1RB1LF_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0RA0RD_1RE0LG_1LB1RF_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
