(* SBC7_5436.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5436) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=111100 d1=111101 d1a=- *)
Lemma sbc7_5436_00 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD0RD_1RF1LE_---0LF_1LG1RA_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5436_01 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1LA_0LA0LE_1LC1LF_0LB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD1RA_0RA0RE_1RC1RF_0RB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5436_02 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RF_0LE1LD_1RB0RF_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5436_03 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RF_0LE1LD_1RB1RF_0RB0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5436_04 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD1RG_0LE---_0LF1LE_1RB1RA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5436_05 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD1RG_0LE---_0LF1LE_1RB1RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5436_06 : ~halts (TM_from_str "1RB0RC_1RC0RA_0RD0RG_1LE0LF_0LA1LE_1LD---_0LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_5436_07 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD0LG_0LF0RE_1RB0LD_1LE1LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD0RG_0RF0LE_1LB0RD_1RE1RF_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_5436_08 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1LE_0LF0RE_1RB0LD_1LE1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1RE_0RF0LE_1LB0RD_1RE1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_5436_09 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1LG_0LF0RE_1RB0LD_1LE1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1RG_0RF0LE_1LB0RD_1RE1RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5436_10 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RD_0LF1RE_0RG1LB_0LA1LF_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5436_11 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RD_0LF1RE_1RG1LB_0LA1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5436_12 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RD_0LG1RE_1RF1LF_---0RA_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5436_13 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RE_0LF1LC_1RG0RA_0LA1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5436_14 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RF_0LE0RA_0LA1LE_0RG0RA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
