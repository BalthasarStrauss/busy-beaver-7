(* SBC7_6345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_6345_00 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0LD_1RE0LE_1LD1LB_0LA1RG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_---0RD_1LE0RE_1RD1RB_0RA1LG_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=01 *)
Lemma sbc7_6345_01 : ~halts (TM_from_str "1RB0RF_1LC1LA_---0LD_1RE0LE_1LD1LB_1LE1RG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_---0RD_1LE0RE_1RD1RB_1RE1LG_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6345_02 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LB_1RE0LE_0LB0LF_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RB_1LE0RE_0RB0RF_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6345_03 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LB_1RE0LE_0LB0RC_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RB_1LE0RE_0RB0LC_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6345_04 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LB_1RE0LE_0LB1LA_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RB_1LE0RE_0RB1RA_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6345_05 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LB_1RE0LE_0LB1LD_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RB_1LE0RE_0RB1RD_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6345_06 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LB_1RE0LE_0LB1RE_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RB_1LE0RE_0RB1LE_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_6345_07 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LB_1RE0LE_0LB1RG_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RB_1LE0RE_0RB1LG_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [0;0;1;0;0;1] [0;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6345_08 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LC_0RE0LB_1LF---_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RC_0LE0RB_1RF---_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6345_09 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LD_0LE0LC_1LA1LB_---1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD0RD_0RE0RC_1RA1RB_---1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6345_10 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_0RD1RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_0LD1LG_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6345_11 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_0RD1RG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_0LD1LG_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6345_12 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_0RD1RG_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_0LD1LG_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6345_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_0RD1RG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_0LD1LG_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6345_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_1RD1RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_1LD1LG_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
