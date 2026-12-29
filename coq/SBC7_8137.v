(* SBC7_8137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8137_00 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_0LF---_1RG0LE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LB_0RF---_1LG0RE_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8137_01 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_0RF---_0LG1LF_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LB_0LF---_0RG1RF_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8137_02 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_1LF---_0LA0LG_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LB_1RF---_0RA0RG_1LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8137_03 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_1LF---_0LA1RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LB_1RF---_0RA1LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8137_04 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_1LF---_0LA1RG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LB_1RF---_0RA1LG_1RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8137_05 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_1LF0LG_0LA0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LB_1RF0RG_0RA0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8137_06 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RB_1LF0LG_0LA1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LB_1RF0RG_0RA1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8137_07 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LB0RD_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RB0LD_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8137_08 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD0RD_1LE1RB_0LG0RF_---0LA_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RD0LD_1RE1LB_0RG0LF_---0RA_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8137_09 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD0RD_1LE1RB_0LG1RF_---0RB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RD0LD_1RE1LB_0RG1LF_---0LB_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8137_10 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD0RD_1LE1RB_0LG1RF_---0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_1RD0LD_1RE1LB_0RG1LF_---0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8137_11 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1LB_1RF0LA_0RC0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8137_12 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1RB_0RF0RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8137_13 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1RB_0RF0RG_0LA0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_8137_14 : ~halts (TM_from_str "1RB1LD_0RC1LB_1LD1RE_0LA1RB_1RF0RF_0LD1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
