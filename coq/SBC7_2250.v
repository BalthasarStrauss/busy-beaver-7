(* SBC7_2250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_00 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_0LG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_0RG0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_02 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_03 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_04 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_05 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_06 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2250_07 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1RC_0LF1LE_0RA0LD_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1LC_0RF1RE_0LA0RD_1RG0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2250_08 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LF0RD_---1RE_1LA0RA_0LG0LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RF0LD_---1LE_1RA0LA_0RG0RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2250_09 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LF0RD_---1RE_1LA0RA_0LG0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RF0LD_---1LE_1RA0LA_0RG0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2250_10 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LF0RD_---1RE_1LA0RA_1RF0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1RF0LD_---1LE_1RA0LA_1LF0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2250_11 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF0LD_1LE0LG_1LF1LC_0RA0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF0RD_1RE0RG_1RF1RC_0LA0RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2250_12 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF0LD_1LE0RA_1LF1LC_0RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF0RD_1RE0LA_1RF1RC_0LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2250_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF0LD_1LE1LG_1LF1LC_0RA0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF0RD_1RE1RG_1RF1RC_0LA0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2250_14 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE---_1RB0LF_1LG0RA_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE---_1LB0RF_1RG0LA_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
