(* SBC7_5980.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5980) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5980_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RF1LD_0RE1RA_---0LB_1LD0RA_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_5980_01 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LC0RD_1RA0LE_1LF1RC_0LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RC0LD_1LA0RE_1RF1LC_0RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5980_02 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5980_03 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_5980_04 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_5980_05 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD0LB_1LA0LG_1RD1RF_0RA---_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD0RB_1RA0RG_1LD1LF_0LA---_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5980_06 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LB_0LE0LC_1LA1RF_1RG0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RB_0RE0RC_1RA1LF_1LG0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5980_07 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LB_1LA0LG_1RD1RF_0RA0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RB_1RA0RG_1LD1LF_0LA0RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111110 d1a=11111 *)
Lemma sbc7_5980_08 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LB_1LA0LG_1RD1RF_0RA0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RB_1RA0RG_1LD1LF_0LA0RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5980_09 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LB_1LA0LG_1RD1RF_0RA0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RB_1RA0RG_1LD1LF_0LA0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5980_10 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LB_1LA0LG_1RD1RF_1LB0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RB_1RA0RG_1LD1LF_1RB0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5980_11 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LB_1LA0LG_1RD1RF_1LE0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RB_1RA0RG_1LD1LF_1RE0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_5980_12 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LC_1RA0LB_---1RF_1LF0RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RC_1LA0RB_---1LF_1RF0LG_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_5980_13 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LD1LC_1RA0LB_---1RF_1LF0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RD1RC_1LA0RB_---1LF_1RF0LG_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5980_14 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LF0LD_1LE0RF_0LB0LE_1RC0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_0RF0RD_1RE0LF_0RB0RE_1LC0LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
