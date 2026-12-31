(* SBC7_11779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11779_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_1LG1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_1RG1RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11779_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE1LF_---0RA_0LG0RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE1RF_---0LA_0RG0LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11779_02 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE1LF_1LC0RA_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE1RF_1RC0LA_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11779_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE1LF_1RC0RA_0LC1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE1RF_1LC0LA_0RC1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=1 *)
Lemma sbc7_11779_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LE1LD_1LC0RA_1RD0RB_0LG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RE1RD_1RC0LA_1LD0LB_0RG---_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11779_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_1LC0LF_1RB---_1LC1RG_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11779_06 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD0LB_0LB0RE_1RF---_0RC0RG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11779_07 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD0LB_1RB0RE_1RF---_0RC0RG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11779_08 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB0RG_1LE0RA_1LC1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB0LG_1RE0LA_1RC1RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11779_09 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1LF_1LE0RA_1LC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1RF_1RE0LA_1RC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11779_10 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1LF_1LE0RA_1LC1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1RF_1RE0LA_1RC1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11779_11 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1LG_1LE0RA_1LC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1RG_1RE0LA_1RC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11779_12 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1LG_1LE0RA_1LC1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1RG_1RE0LA_1RC1RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11779_13 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE0LD_1LB1RG_1LE0RA_1LC1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE0RD_1RB1LG_1RE0LA_1RC1RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11779_14 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0LF_1LB0RA_1LC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1LE1RD_0RB0RF_1RB0LA_1RC0LG_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
