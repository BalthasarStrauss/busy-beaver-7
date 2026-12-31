(* SBC7_14024.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14024) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LG0LD_1LA---_0LF1LC_0RA0LD_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RG0RD_1RA---_0RF1RC_0LA0RD_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14024_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LG0LD_1LA---_0LF1LC_0RA0LD_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0RG0RD_1RA---_0RF1RC_0LA0RD_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC0LF_1LG1RC_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC0RF_1RG1LC_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA---_0LC1LF_0LG---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA---_0RC1RF_0RG---_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RC_0LC1LF_0LG---_1RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LC_0RC1RF_0RG---_1LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0RD_0LC0LF_1LG---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA0LD_0RC0RF_1RG---_0LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC1LF_1LG---_0RG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LB_0RC1RF_1RG---_0LG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RC_0LC1LF_0LG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LC_0RC1RF_0RG---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA1RF_0LC0RC_0RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA0RD_1RA1LF_0RC0LC_0LG---_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14024_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LC_1RF0LD_0RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RC_1LF0RD_0LG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14024_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LF_1RF0LD_0RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RF_1LF0RD_0LG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14024_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LG_1RF0LD_0RA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RG_1LF0RD_0LA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14024_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0RD_1RF0LD_0RG0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0LD_1LF0RD_0LG0RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14024_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0RD_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0LD_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14024_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RB0LD_1LA1RA_1RB1LF_0LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LB0RD_1RA1LA_1LB1RF_0RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
