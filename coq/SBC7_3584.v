(* SBC7_3584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3584_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA0LD_1LA0RG_1RF1LC_1RD0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3584_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA0LD_1LA1LG_1RF1LC_1RD0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3584_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA---_1LF1RG_1LA0LD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA---_1RF1LG_1RA0RD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3584_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA0LG_1LD1RF_0LF0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA0RG_1RD1LF_0RF0LC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3584_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA0RG_1LD1RF_0LF0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA0LG_1RD1LF_0RF0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3584_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA0RG_1LD1RF_0LF0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA0LG_1RD1LF_0RF0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3584_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA0RG_1LD1RF_0LF0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA0LG_1RD1LF_0RF0LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_3584_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA1LG_1LD1RF_0LF0RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA1RG_1RD1LF_0RF0LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3584_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LA1RG_1LD1RF_0LF0RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0RD_1RA1LG_1RD1LF_0RF0LC_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3584_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LC0LB_1RF1RA_1LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3584_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1LC0LD_1RF1RA_1LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3584_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0LD_1RE0LA_0RF1LG_0LC1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3584_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0RD_---0LB_1LF1RG_1LA0LF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0LD_---0RB_1RF1LG_1RA0RF_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3584_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB0RD_---1LE_1LF1RG_1LA0LF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LB0LD_---1RE_1RF1LG_1RA0RF_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3584_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RB1LD_0RE1RA_1RF0LB_0LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
