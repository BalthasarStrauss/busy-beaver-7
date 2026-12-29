(* SBC7_3786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3786_00 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LB0RD_1RE---_0RF1RB_1LG0RA_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3786_01 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LB0RD_1RE---_0RF1RB_1LG0RA_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3786_02 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LD0RD_1RE0LF_0RF0RG_1LC0RA_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3786_03 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LF0RD_1LE0RD_1RB1LC_0LE1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RF0LD_1RE0LD_1LB1RC_0RE1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3786_04 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LF0RD_1LE0RF_1RB1LC_0LE1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RF0LD_1RE0LF_1LB1RC_0RE1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3786_05 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LF0RD_1LE1RB_1RB1LC_0LE1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RF0LD_1RE1LB_1LB1RC_0RE1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3786_06 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LG1RD_1LE0RA_1LA1LE_0LE0RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RG1LD_1RE0LA_1RA1RE_0RE0LB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_3786_07 : ~halts (TM_from_str "1RB0LF_0LC0RC_1LG1RD_1LE0RA_1LA1LE_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1RG1LD_1RE0LA_1RA1RE_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3786_08 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD0RC_1LE0RC_1LA0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_1LD0LC_1RE0LC_1RA0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3786_09 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0LD_1LA0RC_1RD0RG_1LA0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3786_10 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0LD_1LA0RC_1RD0RG_1LA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3786_11 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_0LE---_1RF0RG_1LA1LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3786_12 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_0LE---_1RF0RG_1LA1LF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3786_13 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_1LE---_0LF0RG_1LA1LB_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3786_14 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_1RC1RG_1LA0LF_1LE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
