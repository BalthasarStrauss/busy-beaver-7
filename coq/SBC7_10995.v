(* SBC7_10995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10995_00 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD0LF_1RE0RG_1LB1RB_1LA1RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10995_01 : ~halts (TM_from_str "1RB1RC_0RC0LE_0RD1RG_1LE0RF_1RF0LC_0RA1LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10995_02 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA0RB_1LF---_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA0LB_1RF---_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10995_03 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA0RB_1LF0LA_0LG---_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA0LB_1RF0RA_0RG---_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10995_04 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA0RE_0LA0LF_1LG---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA0LE_0RA0RF_1RG---_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10995_05 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA1RB_---1LF_0LG0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA1LB_---1RF_0RG0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10995_06 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA1RB_---1LF_0LG1LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA1LB_---1RF_0RG1RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10995_07 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA1RB_0LA1LF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA1LB_0RA1RF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10995_08 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RD_0LA1RB_0LA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LD_0RA1LB_0RA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10995_09 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LE_0LA0RB_0RF---_0LC1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10995_10 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LF_0LA0RB_1LD---_0RF1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10995_11 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LF_0LA0RB_1LD1RG_0RE---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10995_12 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1LG_0LE0RF_0LF1LE_1RF1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10995_13 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1RA_0LA0RB_1LD0RF_0RG---_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10995_14 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD1RA_0LA0RB_1LD0RF_1RG---_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
