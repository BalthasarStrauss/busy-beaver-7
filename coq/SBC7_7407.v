(* SBC7_7407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_1LB1RC_0LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1RB1LC_0RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_04 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0LC_1RC---_0LG0LE_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0RC_1LC---_0RG0RE_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_05 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE0RF_1RC---_0LG0LE_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE0LF_1LC---_0RG0RE_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_06 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE1RF_1RC---_0LG0LE_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE1LF_1LC---_0RG0RE_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7407_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LF_0RE1RF_1RC---_0LG0LE_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RF_0LE1LF_1LC---_0RG0RE_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7407_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RA0RB_0RE0RG_0LF1RA_1LA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7407_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LE_0RE---_1RF0RA_1LG0LE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RE_0LE---_1LF0LA_1RG0RE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_7407_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LE_0RE0RA_1LF0RA_0LA1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RE_0LE0LA_1RF0LA_0RA1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_7407_11 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LE_0RE0RA_1LF0RA_0LA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RE_0LE0LA_1RF0LA_0RA1RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_7407_12 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LE_0RE0RC_1LF0RA_0LA1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RE_0LE0LC_1RF0LA_0RA1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [1;1;0;1;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_7407_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LE_0RE0RC_1LF0RA_0LA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RE_0LE0LC_1RF0LA_0RA1RG_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;1;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7407_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB0LF_0RE---_1LF0RA_1LG0RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB0RF_0LE---_1RF0LA_1RG0LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.
