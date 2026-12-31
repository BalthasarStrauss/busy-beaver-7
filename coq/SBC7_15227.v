(* SBC7_15227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_15227_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1LB_1LB0LE_---1LA_1RA1RF_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_15227_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1LB_1LB0LE_---1LA_1RA1RG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15227_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RA_---1RE_1RA1LB_1RD1LF_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15227_03 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_0LE0RA_0RB1LE_0LA0LB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15227_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RE_0LE---_1RA1LB_0RE1LF_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15227_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RE_0LE---_1RA1LB_0RE1LF_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15227_06 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RE_1LC0RE_1RA1LB_1LC0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15227_07 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RE_1LC0RE_1RA1LF_1LC0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15227_08 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RE_1LF0LE_0RC1LB_1LB---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD0LE_1RF0RE_0LC1RB_1RB---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_15227_09 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1LB_---0LE_1LB1LF_1LE0LD_0RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD1RB_---0RE_1RB1RF_1RE0RD_0LG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [0;1;1] [1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15227_10 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1LE_1LF0LE_0LD0RE_1RA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD1RE_1RF0RE_0RD0LE_1LA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15227_11 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15227_12 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LE_1LC0RF_1LC0LE_1RA---_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15227_13 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD1RG_0LE1RF_1RA0LD_1LE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15227_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1LB_1RG0RE_0LF---_1LC1RD_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.
