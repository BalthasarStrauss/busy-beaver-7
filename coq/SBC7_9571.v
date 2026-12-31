(* SBC7_9571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_9571_00 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD1LB_1LE1RF_1RD0LA_0RE0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_9571_01 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD1LB_1LE1RF_1RD0LA_0RE0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_9571_02 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD1RB_0RE0RC_1LF0RB_1LG0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_9571_03 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RD_0RF0LA_0LC1RG_1RA0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_9571_04 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0LA_1LE1RB_1LA0LF_1LG0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0RA_1RE1LB_1RA0RF_1RG0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_9571_05 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0LA_1LE1RB_1LA0LF_1LG0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0RA_1RE1LB_1RA0RF_1RG0LB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9571_06 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_0RE0RG_1LF0LA_1RA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_0LE0LG_1RF0RA_1LA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9571_07 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_0RE1RA_1LF0LA_1RG0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_0LE1LA_1RF0RA_1LG0LF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_9571_08 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_0RE1RG_1LF0LA_0LA0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_0LE1LG_1RF0RA_0RA0LF_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9571_09 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RC_1LB0RG_1LB1RF_0LB1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9571_10 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1LB_1LE1RF_---0LA_0RG0RC_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9571_11 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1LB_1LE1RF_---0LA_0RG0RC_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_9571_12 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RG_1LB0RG_0RF1LF_0LD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_9571_13 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RG_1LB0RG_0RF1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_9571_14 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RG_1LE0RG_0RF1LF_0LD1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
