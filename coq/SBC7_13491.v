(* SBC7_13491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13491_00 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0RE_0RC1LA_1LF---_1RG1RF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13491_01 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0RG_0RE0LE_0LA1LB_---1RC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD0LG_0LE0RE_0RA1RB_---1LC_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13491_02 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD1RE_0RC1LA_0RA---_1RG1RF_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13491_03 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD1RE_0RC1LA_0RA---_1RG1RF_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_13491_04 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RC1LD_1LB1RE_1RG0RF_1RA0RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E D [1] [1] [0;1;1] [1] [0;0;1;0;1;0] [0;0;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13491_05 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD1LA_1LE1RG_1RD0RB_1LE---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13491_06 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD---_1RE0LB_0LF0RE_0RD1RG_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD---_1LE0RB_0RF0LE_0LD1LG_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13491_07 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD0RE_0RE0LB_1RF0LA_1LD0RE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD0LE_0LE0RB_1LF0RA_1RD0LE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13491_08 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD0RE_0RE0LB_1RF0LA_1LD0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0RD0LE_0LE0RB_1LF0RA_1RD0LE_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13491_09 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD1LC_1RD1RE_1RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13491_10 : ~halts (TM_from_str "1RB0LC_1LA1LG_0RD---_1RE0LE_0LB1RF_0RG0LD_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_0LD---_1LE0RE_0RB1LF_0LG0RD_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13491_11 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD---_0RE0LE_0LB0RF_1LB1RF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD---_0LE0RE_0RB0LF_1RB1LF_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13491_12 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD---_1RE0LE_0LF0RE_0RA0LC_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD---_1LE0RE_0RF0LE_0LA0RC_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13491_13 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD0LE_1RE---_0LB1RF_0RG0LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD0RE_1LE---_0RB1LF_0LG0RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_13491_14 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD1RG_1RE1LA_1RG0RF_0RC---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C C G [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
