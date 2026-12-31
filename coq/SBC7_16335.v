(* SBC7_16335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16335_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_0LC1LD_1RF0LE_0LB0RD_---0RA_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_0RC1RD_1LF0RE_0RB0LD_---0LA_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16335_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_0LD1RC_0RB1LA_1LF0RB_1LC0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_0RD1LC_0LB1RA_1RF0LB_1RC0RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16335_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0RA_1RE0LF_0LF---_1LB1LC_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16335_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_0RD0RA_1RE0LF_0LF---_1LB1LC_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16335_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_---0LA_0LB1LB_0LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_---0RA_0RB1RB_0RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16335_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_0RD0LA_0LB1LC_0LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_0LD0RA_0RB1RC_0RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16335_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LF0LE_1RF0LC_1RE0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16335_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LF0LE_1RF0LC_1RF0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16335_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RD1RA_0RF0LA_---0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16335_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RD1RA_0RF0LA_0LC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16335_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RD1RA_0RG0LF_---1LE_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16335_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RF_1RD1RA_0RF0LA_1RB0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16335_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LA_0LC---_1LF1LB_1RB0RA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16335_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RE_1LC0RB_---0LF_1RA1LF_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_16335_14 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0RE_1LA0LG_1RA1RB_0LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD0LE_1RA0RG_1LA1LB_0RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1] [1;0;1;1] 15000%N. Qed.
