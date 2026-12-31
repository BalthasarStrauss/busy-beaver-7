(* SBC7_14627.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14627) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_14627_00 : ~halts (TM_from_str "1RB0RC_0RC0LD_1RD0RE_1LE1RB_0LF0LE_1LG1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1LD0LE_1RE1LB_0RF0RE_1RG1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14627_01 : ~halts (TM_from_str "1RB0RC_0RC0LD_1RD1LG_1LE1RB_1LF0LE_1LC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1LD1RG_1RE1LB_1RF0RE_1RC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14627_02 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD0RF_1LE0LF_1LA1RA_1LG0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14627_03 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RD_0RE---_1LG1LF_0RB0RF_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14627_04 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RG_0RB---_1LF0LB_0LA1RG_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14627_05 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD1RG_0RB0RD_1LF0LB_0LA1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14627_06 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LB0RA_1LC1LG_1LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RB0LA_1RC1RG_1RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14627_07 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB0RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB0LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14627_08 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14627_09 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB1RG_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB1LG_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14627_10 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LE0RA_1LC0LE_1LE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RE0LA_1RC0RE_1RE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14627_11 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LE0RA_1LC0LE_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RE0LA_1RC0RE_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14627_12 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0RG_1LE0RA_1LF0LE_0LA0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0LG_1RE0LA_1RF0RE_0RA0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14627_13 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RG_1LB1LA_0LF0LD_1RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14627_14 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD1RG_1LE0RB_1RA0RB_1LD---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
