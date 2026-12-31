(* SBC7_9915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9915_00 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD1RG_0RB---_0LA0RA_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD1LG_0LB---_0RA0LA_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_9915_01 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LA_0RE0RC_0LF1LG_1LB0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RA_0LE0LC_0RF1RG_1RB0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_9915_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB1RB_0LA0RC_1LE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB1LB_0RA0LC_1RE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9915_03 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB1RB_0RA1LG_0LB---_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB1LB_0LA1RG_0RB---_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9915_04 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1LB1RB_1RA1LG_---0LB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0RB_1RB1LB_1LA1RG_---0RB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9915_05 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0RB_1LE1RA_---0RA_0LG1RG_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9915_06 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0RF_1LB---_1LA1LF_0LG0LA_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RE_1LD0LF_1RB---_1RA1RF_0RG0RA_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9915_07 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_0RE0LA_0LF0RG_0LA0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9915_08 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_0RE0LA_1LC0RG_0LA0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9915_09 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_0RE0LF_0LF0RG_0LA0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9915_10 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_0RE0LF_0LF0RG_0LA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9915_11 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_0RE0RE_0LF0RG_0LA0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9915_12 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_0RE0RE_0LF0RG_0LA1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9915_13 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_1LB0RG_0RC0RE_0LA1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9915_14 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD1RA_1RE0LA_0LA0RG_0LA0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
