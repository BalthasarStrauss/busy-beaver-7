(* SBC7_3246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3246_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0RE1RA_1LD0LF_1LG1LG_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3246_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD0LF_0LA0LG_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3246_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD0LF_0LA0LG_0RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3246_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD0LF_0LA0LG_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3246_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD0LF_0LA0LG_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3246_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD0LF_0LA0LG_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3246_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD0LF_0LA0LG_0RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_3246_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_1LE1RA_1RD0LF_0LA0LG_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3246_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RD_0LA1RG_1RF0LG_1LG0RB_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 8%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3246_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RD_0LA1RG_1RF1RF_1LG0RB_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 8%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3246_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RE_1LA0RC_1LF0LA_1RA1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LE_1RA0LC_1RF0RA_1LA1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3246_11 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RE_1LA0RC_1LF1LC_1RA1LG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LE_1RA0LC_1RF1RC_1LA1RG_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3246_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RE_1LE1LF_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LE_1RE1RF_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3246_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0LA0RG_1RF0LD_1LC1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3246_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_1LA1RC_1LF1LF_0LB0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_1RA1LC_1RF1RF_0RB0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
