(* SBC7_8059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8059_00 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RB_1LE1RB_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LB_1RE1LB_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8059_01 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RB_1LE1RB_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LB_1RE1LB_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8059_02 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RB_1LE1RB_0LF0LB_0LA0LE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LB_1RE1LB_0RF0RB_0RA0RE_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8059_03 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RD_1LE0LG_0LF---_0LA0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LD_1RE0RG_0RF---_0RA0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8059_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RE_1LE1LA_0LF0LG_0LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LE_1RE1RA_0RF0RG_0RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8059_05 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RE_1LE1RB_0LF0LG_0LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LE_1RE1LB_0RF0RG_0RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8059_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RG_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LG_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8059_07 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE0LG_0LF---_0LA0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE0RG_0RF---_0RA0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8059_08 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE0RF_1LF---_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE0LF_1RF---_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8059_09 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE0RF_1LF---_0LA1RB_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE0LF_1RF---_0RA1LB_1RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8059_10 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE0RG_0LF---_0LA0LE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE0LG_0RF---_0RA0RE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8059_11 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE0RG_0LF---_0LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE0LG_0RF---_0RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8059_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE1LA_0LF---_0LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE1RA_0RF---_0RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8059_13 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE1LA_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE1RA_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_8059_14 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LB0RD_1LE1LA_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RB0LD_1RE1RA_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.
