(* SBC7_10417.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10417) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10417_00 : ~halts (TM_from_str "1RB1LG_1RC0LC_0LD1LE_0LA0RE_0RF0LD_1LB1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_0RD1RE_0RA0LE_0LF0RD_1RB1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10417_01 : ~halts (TM_from_str "1RB1LG_1RC0LC_0LD1RF_1RF1LE_1LC0RC_0RE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RC_0RD1LF_1LF1RE_1RC0LC_0LE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10417_02 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LC_1LE1RF_0LB---_1RA---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_03 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_1RA---_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_04 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LC_1LE1RF_0LB0RC_1RA---_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_05 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LD_1LE1RF_0LB1LG_0RA---_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_06 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RD_0LB1RF_---0RA_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_07 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0LB_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_08 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0LC_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_09 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0LD_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_10 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0LF_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_11 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RA_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_12 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RB_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10417_14 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LE_1LE1RF_0LB---_0RA0RC_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
