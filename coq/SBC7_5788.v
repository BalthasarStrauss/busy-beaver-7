(* SBC7_5788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5788_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RE_1RA0LG_1RF0LD_1RC0RB_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5788_01 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RE_1RA0LG_1RF0LG_1RC0RB_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5788_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RE_1RA0LG_1RF0LG_1RC0RB_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5788_03 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RF_0LA0LG_1RC1RB_1RE0LC_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5788_04 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RF_0LA0LG_1RC1RB_1RE0LG_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_5788_05 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RF_1RD0LE_1LF1LD_1RG1RA_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_5788_06 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RG_1LE0RA_0LF0LD_1RB0LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LG_1RE0LA_0RF0RD_1LB0RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_5788_07 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RG_1LE0RA_0LF0LD_1RB0LG_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LG_1RE0LA_0RF0RD_1LB0RG_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5788_08 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LC_1RA0LC_1RF0LG_1LD0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5788_09 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LC_1RA0LC_1RF1RB_1LD0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5788_10 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LC_1RA0LC_1RF1RF_1LC0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5788_11 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RA_0LA0RG_1LC1RF_0RC0LG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5788_12 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA0RE_0LC0LC_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5788_13 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA0RE_0LC0LC_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5788_14 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RF_0LA0RE_0LC0LC_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
