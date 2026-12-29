(* SBC7_5792.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5792) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5792_00 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RG_0LA1RE_0LF0LA_1LD0RB_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5792_01 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LB_1RE0LE_0RF1LG_1LG1RB_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5792_02 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG0LB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5792_03 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_0RE0RD_1LF0RC_0LG1LB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5792_04 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_1LE0RA_0LF0LF_0LG0RG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_5792_05 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LE_1LE0RA_0LG0RF_1RA1LE_0LF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_5792_06 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_0RE1RC_1RF0RB_1LC1LG_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5792_07 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LE_0RE0LF_1LF0LB_0LC1RG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RE_0LE0RF_1RF0RB_0RC1LG_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5792_08 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LE_0RE1LA_1LF0LB_0LC0RG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RE_0LE1RA_1RF0RB_0RC0LG_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5792_09 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LE_0RE1LA_1LF0LB_0LC1RG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RE_0LE1RA_1RF0RB_0RC1LG_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5792_10 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1LE_0RE1LA_1LF0LB_0LC1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1RE_0LE1RA_1RF0RB_0RC1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010110 d1a=01011 *)
Lemma sbc7_5792_11 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RC_0LE0LE_1RF1LF_0LG0RA_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5792_12 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RD_1RE0LE_0RF1LG_1LG1RB_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_5792_13 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RE_1LC0RA_0LF1RF_1LE0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5792_14 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RF_0RE0RD_1LF0RC_0LG0LB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
