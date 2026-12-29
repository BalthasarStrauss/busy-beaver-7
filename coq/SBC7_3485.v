(* SBC7_3485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3485_00 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LE_0RE0RA_1LF0RC_0LC0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3485_01 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LE_1RE0RA_1LF0RC_---0LG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3485_02 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RB_1RE0RG_1LF0RC_1LE0LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3485_03 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RB_1RE1RG_1LF0RC_1LE0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=00 d1a=01 *)
Lemma sbc7_3485_04 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RB_1RE1RG_1LF0RC_1LE0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3485_05 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0RC_1LA0LF_1LD0LG_0LA1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0LC_1RA0RF_1RD0RG_0RA1LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3485_06 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1LF_1LA0RC_1LD0RA_0LG0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1RF_1RA0LC_1RD0LA_0RG0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3485_07 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1LG_1LA0LF_1LD0RA_0LA0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1RG_1RA0RF_1RD0LA_0RA0LF_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3485_08 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD1LG_1LA0LF_1LD0RA_0LA1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD1RG_1RA0RF_1RD0LA_0RA1LB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3485_09 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD0RA_1LE1RD_1LF1LA_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD0LA_1RE1LD_1RF1RA_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3485_10 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD0RE_1LE1RG_1RC0LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat E C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3485_11 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0RG_1LA1RC_---0LF_1RC1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD0LG_1RA1LC_---0RF_1LC1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3485_12 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1RC_1LA1RC_---0LF_1LB1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD1LC_1RA1LC_---0RF_1RB1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3485_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1RC_1LA1RC_---0LF_1LC1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD1LC_1RA1LC_---0RF_1RC1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3485_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1RC_1LA1RC_---0LF_1RC1LG_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD1LC_1RA1LC_---0RF_1LC1RG_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.
