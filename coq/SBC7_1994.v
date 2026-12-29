(* SBC7_1994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1994_00 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD0LA_1LE---_1RF1LE_0RD1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1994_01 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD1LE_0RE---_0LF1RF_1RB0LG_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD1RE_0LE---_0RF1LF_1LB0RG_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1994_02 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD1LE_0RE---_1LF0RF_0LC0RB_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD1RE_0LE---_1RF0LF_0RC0LB_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1994_03 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD1LE_0RE0LB_1LF0RF_0LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1994_04 : ~halts (TM_from_str "1RB0LC_1LA0RA_0LD---_0RE0LB_1LF0RG_1RG1LF_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=000 d1a=001 *)
Lemma sbc7_1994_05 : ~halts (TM_from_str "1RB0LC_1LA0RA_0LD---_1RD0LE_1RG1LF_0LB1LD_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_0RD---_1LD0RE_1LG1RF_0RB1RD_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;0;0] [1;1;1] [0;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_1994_06 : ~halts (TM_from_str "1RB0LC_1LA0RA_0RD---_1RE0LE_1LF1RE_0LB1LG_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_0LD---_1LE0RE_1RF1LE_0RB1RG_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1994_07 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_0RE1LB_1RF1LE_1LA1RG_1LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_1994_08 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_1LB0LE_1RF0LC_0RG1RG_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD---_1RB0RE_1LF0RC_0LG1LG_1RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1994_09 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_1LE1LB_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_1994_10 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_1RE0LF_0RF0RA_1LG0RD_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_1RD---_1LE0RF_0LF0LA_1RG0LD_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1994_11 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_1RE1LB_1LA1RF_1LG0RE_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1994_12 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD---_1RE1LB_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=11 d1=10 d1a=- *)
Lemma sbc7_1994_13 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD---_1RE0LF_1LF1RD_1RD1LG_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD---_1LE0RF_1RF1LD_1LD1RG_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1] [1;0] [1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1011 d1=0111 d1a=01 *)
Lemma sbc7_1994_14 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD1LE_1RD1RB_---1LF_0LB0LG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD1RE_1LD1LB_---1RF_0RB0RG_1RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [1] 15000%N. Qed.
