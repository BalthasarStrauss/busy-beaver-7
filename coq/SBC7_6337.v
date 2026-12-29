(* SBC7_6337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6337_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_1RC0LB_1RF1LC_0RB---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_6337_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0RD_---1LC_1RF0LG_1RA0LD_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6337_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE1RD_---0RC_1LA0LB_0RB1LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6337_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE1RD_---0RC_1LA0LE_0RB0LF_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6337_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE1RD_---0RC_1LA0LE_0RB1LC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=001100 d1a=- *)
Lemma sbc7_6337_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_0LE0LA_0LB---_1RF0RC_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [0;0;1;1;0;0] [0;0;1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6337_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6337_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6337_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6337_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE0RE_1RA0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE0LE_1LA0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6337_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE0RF_0LF0LE_1RC0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE0LF_0RF0RE_1LC0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6337_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE1LC_0LF0LE_1RC0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE1RC_0RF0RE_1LC0RD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6337_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE1LC_0LF0LE_1RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE1RC_0RF0RE_1LC1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6337_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RA0LD_1LE1LE_0LF0LE_1RC1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_0LA0RD_1RE1RE_0RF0RE_1LC1LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6337_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RE0LD_1RE1LF_1RA0RD_0LA0LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
