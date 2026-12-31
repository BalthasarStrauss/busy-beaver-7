(* SBC7_9135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9135_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA---_0LB1LG_1RB1RD_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA---_0RB1RG_1LB1LD_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9135_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA---_0LB1RC_1RB1LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA---_0RB1LC_1LB1RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9135_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA---_0LB1RC_1RB1LD_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA---_0RB1LC_1LB1RD_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9135_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA---_1RC1LD_1RB0LB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA---_1LC1RD_1LB0RB_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9135_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA---_1RC1LD_1RB0LB_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA---_1LC1RD_1LB0RB_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9135_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA0LG_0LB1LF_1RD---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA0RG_0RB1RF_1LD---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9135_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA0RB_1LD1LF_1RB---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA0LB_1RD1RF_1LB---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9135_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA0RC_0LB1RF_0RE1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA0LC_0RB1LF_0LE1RD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9135_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA0RD_0LB1LF_1RG---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA0LD_0RB1RF_1LG---_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_9135_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA0RF_0LB1RB_0RD1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_9135_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA0RF_0LB1RB_0RD1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9135_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA1LC_0LB0RD_1RB---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA1RC_0RB0LD_1LB---_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9135_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA1RB_0LB1LG_0RD---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA1LB_0RB1RG_0LD---_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9135_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0LA1RF_0LB1RC_1RC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0RA1LF_0RB1LC_1LC0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9135_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1LF_0RA0RB_0LF---_1RB1LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD1RF_0LA0LB_0RF---_1LB1RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
