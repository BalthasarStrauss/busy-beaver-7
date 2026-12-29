(* SBC7_5419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5419_00 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0LG_0RF0LE_0LF1LE_1RF1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5419_01 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RF_0RF0LE_0LF1LE_1RG1RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_5419_02 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RF_1LB0LE_1RF1LC_1RG1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1001 *)
Lemma sbc7_5419_03 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1RF_1LE0LD_1RA0LC_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_1RD1LF_1RE0RD_1LA0RC_0RF0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_5419_04 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1RG_1LF0LE_---1LC_1RC1LA_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_5419_05 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1RG_1LF0LE_---1LC_1RC1LA_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5419_06 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1RG_1RF0LE_1LC1LC_1RE0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5419_07 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0LB_1LB1RG_0LF1LB_1RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5419_08 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0LB_1LB1RG_0LF1LB_1RF1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5419_09 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RG---_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5419_10 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RG---_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5419_11 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RG_1LB1LA_1LB0LF_0LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5419_12 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LA_1LC1RF_0LA0LF_0RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5419_13 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LF_1LB0RB_1LG0LD_---0RA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5419_14 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_0LB0LG_0RF1RE_1LD---_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
