(* SBC7_2933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_2933_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_0LB0RF_1LD1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_0RB0LF_1RD1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_2933_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_0LB1LG_1LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_0RB1RG_1RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_2933_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_0LB1RE_1LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_0RB1LE_1RD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110100 d1=110110 d1a=11 *)
Lemma sbc7_2933_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_0LB1RE_1LD1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_0RB1LE_1RD1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2933_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_1RC0RG_---1RE_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_1LC0LG_---1LE_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2933_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RA_1RC1LG_1LD1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LA_1LC1RG_1RD1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_2933_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RG_0LB0RF_1LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LG_0RB0LF_1RD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_2933_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE0RG_0LB1RE_1LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE0LG_0RB1LE_1RD0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_2933_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_0LE1LG_0LB0RF_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_0RE1RG_0RB0LF_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_2933_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_1LE0RA_1LA0LG_1LD1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_1RE0LA_1RA0RG_1RD1LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_2933_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_1LE0RA_1LA0LG_1LD1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_1RE0LA_1RA0RG_1RD1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_2933_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LA_1LE0RA_1LA1LG_1LD1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RA_1RE0LA_1RA1RG_1RD1LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_2933_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LD_0LE0LE_1LF0RA_1LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RD_0RE0RE_1RF0LA_1RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_2933_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LD_0LE0LE_1LF1LG_1LA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RD_0RE0RE_1RF1RG_1RA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_2933_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LC1LD_0LG0LE_1LF0RA_1LA0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RC1RD_0RG0RE_1RF0LA_1RA0LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.
