(* SBC7_3245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3245_00 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE0RC_1LG1RF_0LC1LA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE0LC_1RG1LF_0RC1RA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3245_01 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE0RC_1RB0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE0LC_1LB0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3245_02 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3245_03 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3245_04 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3245_05 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3245_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LF_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RF_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3245_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LF_1RB0LF_1LG1LB_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RF_1LB0RF_1RG1RB_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3245_08 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RA_1LE1LF_1RB0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LA_1RE1RF_1LB0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3245_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0RE0RA_1LD0LF_1LG---_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3245_10 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RB_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_3245_11 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0RE0RA_1LD0LF_1LG1LA_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3245_12 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0RE1RA_1LD0LF_1LG0RE_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_3245_13 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0RE1RA_1LD0LF_1LG1LA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_3245_14 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RB_0RE1RA_1LD0LF_1LG1LA_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.
