(* SBC7_8100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8100_00 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD1LE_0LA1RF_0RD1LD_0RB1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8100_01 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD0RF_1LE0RG_0LA0RE_1LD1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8100_02 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD0RF_1LE1RG_0LA0RE_1LD1RA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8100_03 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD0RF_1LE1RG_0LA0RE_1LF1RA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_8100_04 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD---_1LA0LB_0RG1RF_1RA0RB_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_8100_05 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0LG_1LB0LC_0RF1RE_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0RG_1RB0RC_0LF1LE_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_8100_06 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0LG_1LB0LC_0RF1RE_0RC0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0RG_1RB0RC_0LF1LE_0LC0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8100_07 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1LE_0LA0LE_0RF0RG_1RD1RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8100_08 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1LE_0LA0LE_0RF1RG_1RD1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_8100_09 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1LE_0LA0LG_0RF---_1RD1RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8100_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1LE_0LA0LG_0RF---_1RD1RA_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8100_11 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LE_0RF0LE_1RD1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8100_12 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LE_0RF0RG_1RD1LB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8100_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LE_0RF0RG_1RD1LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8100_14 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD1RA_0LA0LE_0RF0RG_1RD1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.
