(* SBC7_12629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12629_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA1RB_1RF0LB_0LA1LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA1LB_1LF0RB_0RA1RF_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12629_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0LA1RF_1RA0LB_0LC0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0RA1LF_1LA0RB_0RC0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_02 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD0RD_0LA0RF_0LB0RC_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD0LD_0RA0LF_0RB0LC_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12629_03 : ~halts (TM_from_str "1RB1LE_0RC1RE_1RD0LA_1LE1LG_0RB0LF_1LC---_0LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12629_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RF_0RA0LC_0LD0LE_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12629_05 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RA_0RA1RE_0LA0RG_0LG---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_12629_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LC1RD_1RE0RF_0LA1LB_1LG---_0LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G D [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_07 : ~halts (TM_from_str "1RB1LE_1LC0LD_0RE0RB_1RC0LF_1LF0RF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RD_0LE0LB_1LC0RF_1RF0LF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_08 : ~halts (TM_from_str "1RB1LE_1LC0LG_---1RD_1RB0RE_1LF1LD_0LA0RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---1LD_1LB0LE_1RF1RD_0RA0LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_09 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LA1RD_0LG0RE_0LF1RB_0RB0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LD_0RA1LD_0RG0LE_0RF1LB_0LB0RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12629_10 : ~halts (TM_from_str "1RB1LE_1RC---_0RD0LE_1LE1RA_0LF0RG_0LG0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_11 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LG_0LA0LA_0LF1LB_1RC0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1RG_0RA0RA_0RF1RB_1LC0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1LF_---0LA_0LB0LG_0LA0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1RF_---0RA_0RB0RG_0RA0LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_13 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0LA0RE_0LB1LD_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0RA0LE_0RB1RD_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12629_14 : ~halts (TM_from_str "1RB1LE_1RC0LG_1LD1LF_0RD0LA_0LB0RF_0RF0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RG_1RD1RF_0LD0RA_0RB0LF_0LF0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
