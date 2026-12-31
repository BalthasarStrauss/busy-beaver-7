(* SBC7_11842.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11842) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11842_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1RE_0LA1LD_1RF0RB_0LD0LD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11842_01 : ~halts (TM_from_str "1RB1RE_1RC1LA_0LD---_0RA1LA_0RG0LF_1RD1LG_0LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11842_02 : ~halts (TM_from_str "1RB1RE_1RC1LA_0LD---_0RG0LE_1RD1LF_0LB1RD_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_11842_03 : ~halts (TM_from_str "1RB1RE_1RC1LA_0RD0RE_0LE---_1LF0RB_1LG0LF_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RA_0LD0LE_0RE---_1RF0LB_1RG0RF_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11842_04 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD---_0LE0RF_1RG1LD_0RG0LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11842_05 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0LG_0LE0RA_1RG0RF_0RD---_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11842_06 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RB_0LA0RF_1LB0LE_1RG0RD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11842_07 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RB_0LA0RF_1LB0LE_1RG1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11842_08 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RB_1LB0RF_1LB0LE_1RG1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11842_09 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RG_1LB0RB_1RB0LF_0LA1LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_11842_10 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD1RG_1LE0RB_1RB0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11842_11 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LB1LF_0RF0LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11842_12 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LB1LF_0RF0LB_0RA0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11842_13 : ~halts (TM_from_str "1RB1RE_1RC1LB_0RD1LE_1LB1LF_0RG0LB_0RA---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11842_14 : ~halts (TM_from_str "1RB1RE_1RC1LB_1LB1RD_1RE0RC_0RF0LF_0LF1LG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
