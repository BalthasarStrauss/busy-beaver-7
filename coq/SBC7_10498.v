(* SBC7_10498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10498_00 : ~halts (TM_from_str "1RB1RA_1LB0LC_1RD0LA_0RE0LA_---1RF_0RG0RG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10498_01 : ~halts (TM_from_str "1RB1RA_1LB0LC_1RD0LA_0RE0LA_---1RF_1LE0RG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10498_02 : ~halts (TM_from_str "1RB1RA_1LB0RC_0RF1LD_0LE0RB_1RC0LA_0LG1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10498_03 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LF_1LE0RA_1RD---_0LC0LG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RF_1RE0LA_1LD---_0RC0RG_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10498_04 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LG_0LE0LC_1LF0RF_1RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RG_0RE0RC_1RF0LF_1LE1LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10498_05 : ~halts (TM_from_str "1RB1RA_1LB1RC_0RA1RD_1RE0LG_1RF1LA_1LG---_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10498_06 : ~halts (TM_from_str "1RB1RA_1LB1RC_0RA1RD_1RE0LG_1RF1RA_1LG---_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10498_07 : ~halts (TM_from_str "1RB1RA_1LB1RC_1RF1RD_0RE---_1LA1LG_0RG0RA_1LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10498_08 : ~halts (TM_from_str "1RB1RA_1LC---_---1LD_1LE1LG_1RF0LD_1LA0RE_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_---1RD_1RE1RG_1LF0RD_1RA0LE_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10498_09 : ~halts (TM_from_str "1RB1RA_1LC---_---1LD_1LE1LG_1RF0LD_1LA0RG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_---1RD_1RE1RG_1LF0RD_1RA0LG_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10498_10 : ~halts (TM_from_str "1RB1RA_1LC---_---1LD_1LE1LG_1RF0LD_1RA0RE_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_---1RD_1RE1RG_1LF0RD_1LA0LE_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10498_11 : ~halts (TM_from_str "1RB1RA_1LC---_---1LD_1LE1LG_1RF0LD_1RA0RG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_---1RD_1RE1RG_1LF0RD_1LA0LG_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10498_12 : ~halts (TM_from_str "1RB1RA_1LC---_0LA0LD_1RE1LC_1LF1RG_1RE1LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10498_13 : ~halts (TM_from_str "1RB1RA_1LC---_0LA0RD_0RG1LE_0LF0RC_1RD0LA_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10498_14 : ~halts (TM_from_str "1RB1RA_1LC---_0LE0RD_0RF0LB_1RD1LC_1LC1RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
