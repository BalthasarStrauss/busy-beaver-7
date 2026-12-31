(* SBC7_10108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10108_00 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD---_1LE0RE_0LB0RC_1RA0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD---_1RE0LE_0RB0LC_1LA0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10108_01 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RG_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10108_02 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LD_1LE1RG_0RA---_0LB0RC_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10108_03 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LD_1LE1RG_0RA---_0LB0RC_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10108_04 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LG_1LE0RG_0LA---_0LC1LE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD0RG_1RE0LG_0RA---_0RC1RE_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10108_05 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LG_1LE0RG_0LA---_0LC1LE_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD0RG_1RE0LG_0RA---_0RC1RE_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10108_06 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LG_1LE1LB_0LA---_0LC1LE_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_0LD0RG_1RE1RB_0RA---_0RC1RE_0RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10108_07 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0LG_1LE1RB_0LA---_0LG0RC_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10108_08 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0RB_1LE0RG_0LF---_0RG0LA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10108_09 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0RG_1LE0RB_0LA0LD_1RA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10108_10 : ~halts (TM_from_str "1RB1LF_1RC1LF_0RD0RG_1LE0RB_0LA0LD_1RB0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10108_11 : ~halts (TM_from_str "1RB1LF_1RC1LF_1LD0RA_1LE0LD_1RB0RA_0LG0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RF_1RD0LA_1RE0RD_1LB0LA_0RG0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10108_12 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD0RB_1LE0RA_1RB0LF_0RG0LA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10108_13 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD0RG_1LE0RA_0LA0LD_0RE0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10108_14 : ~halts (TM_from_str "1RB1LF_1RC1LF_1RD1LC_1LC1RE_1RF0RD_0RG0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
