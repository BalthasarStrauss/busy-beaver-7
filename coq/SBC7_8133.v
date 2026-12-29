(* SBC7_8133.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8133) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8133_00 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8133_01 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RB_0LF---_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RB_1RE1LB_0RF---_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8133_02 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RB_1LF---_0LA0RG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RB_1RE1LB_1RF---_0RA0LG_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_8133_03 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RB_1LF---_0LA1RG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RB_1RE1LB_1RF---_0RA1LG_1RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8133_04 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RB_1LF0LG_0LA1RE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RB_1RE1LB_1RF0RG_0RA1LE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8133_05 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LB_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RB_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8133_06 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LG_1LE1RB_0LF---_0LA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RG_1RE1LB_0RF---_0RA0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8133_07 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LG_1LE1RB_0LF---_0LA0LE_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RG_1RE1LB_0RF---_0RA0RE_0LG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8133_08 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LG_1LE1RB_0LF---_0LA0LE_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RG_1RE1LB_0RF---_0RA0RE_0LG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_8133_09 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LG_1LE1RB_1LF---_0LA1RC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RG_1RE1LB_1RF---_0RA1LC_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8133_10 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0LG_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0RG_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8133_11 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8133_12 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA0LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA0RG_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8133_13 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_0LF---_0LA1RG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_0RF---_0RA1LG_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8133_14 : ~halts (TM_from_str "1RB1LD_0RC1LB_0RD0RD_1LE1RB_0LF---_1RG0LE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RB_0LD0LD_1RE1LB_0RF---_1LG0RE_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
