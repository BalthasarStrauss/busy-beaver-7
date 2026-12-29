(* SBC7_7708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7708_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LG_1LE1RB_1LF0RB_0LA1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RG_1RE1LB_1RF0LB_0RA1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7708_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0LG_1LE1RB_1LF0RB_0LA1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0RG_1RE1LB_1RF0LB_0RA1LE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_7708_02 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LC_0RE0RF_---1RD_0RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_7708_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LE_1RB0LE_1RF0LG_1RD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RE_1LB0RE_1LF0RG_1LD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_7708_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LE_1RB0LE_1RF1LG_1RD0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RE_1LB0RE_1LF1RG_1LD0RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=110 d1a=11 *)
Lemma sbc7_7708_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LE_1RB0LE_1RF1LG_1RD0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RE_1LB0RE_1LF1RG_1LD0RA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [1;1;0] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111 d1=110 d1a=11 *)
Lemma sbc7_7708_06 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LE_1RB0LE_1RF1LG_1RD0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RE_1LB0RE_1LF1RG_1LD0RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [1;1;0] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7708_07 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD---_1LE1RF_1LF0LE_0LG0RA_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD---_1RE1LF_1RF0RE_0RG0LA_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7708_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD---_1LE1RG_1LF0LE_1RB0RA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD---_1RE1LG_1RF0RE_1LB0LA_0RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7708_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB---_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB---_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=101 d1a=101 *)
Lemma sbc7_7708_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LB_1RE0LB_1RB0RF_---1RG_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;1] [1;1;1] [1;0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7708_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RC0LB_1RE0LB_1RB0RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7708_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RC0LB_1RE0LB_1RB0RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7708_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RC0LB_1RE0LB_1RB0RF_0RB1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7708_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RC0LB_1RE0LG_1RG0RF_0RB0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
