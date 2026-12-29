(* SBC7_5180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5180_00 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD0RD_0LE1LG_1RF0LD_0RG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_1RD0LD_0RE1RG_1LF0RD_0LG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5180_01 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD0RD_1LE1RB_1RA0RB_1LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_1RD0LD_1RE1LB_1LA0LB_1RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5180_02 : ~halts (TM_from_str "1RB0RC_0RC0LF_1LD1RG_1LE0RB_1RA0RB_1LD---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5180_03 : ~halts (TM_from_str "1RB0RC_0RC0LF_1RD1LE_0RE0LA_1LF0LB_0LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_1LD1RE_0LE0RA_1RF0RB_0RC1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5180_04 : ~halts (TM_from_str "1RB0RC_0RC0LF_1RD1LE_0RE0LA_1LF1RD_0LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_1LD1RE_0LE0RA_1RF1LD_0RC1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5180_05 : ~halts (TM_from_str "1RB0RC_0RC0LG_0LD1RF_1LE0RB_0LA0LF_0RD0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5180_06 : ~halts (TM_from_str "1RB0RC_0RC0LG_0LD1RF_1LE0RB_0LA0LF_1LC0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5180_07 : ~halts (TM_from_str "1RB0RC_0RC0LG_0LD1RG_1LE0RB_0LA1RF_---0LC_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5180_08 : ~halts (TM_from_str "1RB0RC_0RC0LG_0LD1RG_1LE0RB_0LA1RF_---0RD_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_5180_09 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD0RF_0LE0RA_1LF---_0LG0RA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5180_10 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD0RF_0LE0RA_1LF---_0LG1LC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5180_11 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD1RC_0LE0RA_1LF---_0LG0RA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5180_12 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD1RC_0LE0RA_1LF---_0LG1LC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5180_13 : ~halts (TM_from_str "1RB0RC_0RC0LG_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RG_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5180_14 : ~halts (TM_from_str "1RB0RC_0RC0LG_1LD1RG_0LE---_0LF0LD_1RG1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RG_1RD1LG_0RE---_0RF0RD_1LG1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
