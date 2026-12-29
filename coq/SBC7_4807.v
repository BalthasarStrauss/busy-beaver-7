(* SBC7_4807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4807_00 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_1RB0LF_1LA1RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RD0RC_1LB0RF_1RA1LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4807_01 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LD0LC_1RB0LF_1LD1RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RD0RC_1LB0RF_1RD1LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=100110 d1a=- *)
Lemma sbc7_4807_02 : ~halts (TM_from_str "1RB0RA_1LC1LE_1LE0RD_0RG1RC_1RC0LF_0LB---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1RE0LD_0LG1LC_1LC0RF_0RB---_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4807_03 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA0LD_1LB0RF_---1RD_0LA0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4807_04 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA0LD_1LB0RF_---1RD_0LA0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4807_05 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA0LD_1RA1LG_---1RF_---0RD_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4807_06 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA0LD_1RA1LG_---1RF_0LG0RD_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4807_07 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA0LD_1RA1LG_---1RF_0RD0LE_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4807_08 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RA0LD_1RA1LG_1LC1RF_---0RD_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4807_09 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RB0LD_1LB0LF_1RD1RA_0LG0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LB0RD_1RB0RF_1LD1LA_0RG0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4807_10 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RB0LD_1LB0LF_1RF1RA_0RD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LB0RD_1RB0RF_1LF1LA_0LD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4807_11 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RB0LD_1LB0LG_0RF1RA_0LC0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LB0RD_1RB0RG_0LF1LA_0RC0RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_4807_12 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RB0LD_1LB1LF_1RC1RA_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LB0RD_1RB1RF_1LC1LA_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat A D E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4807_13 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RB0LD_1LB1LF_1RF1RA_1LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LB0RD_1RB1RF_1LF1LA_1RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4807_14 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RB0LD_1LB1LF_1RF1RA_1LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RE_1LB0RD_1RB1RF_1LF1LA_1RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
