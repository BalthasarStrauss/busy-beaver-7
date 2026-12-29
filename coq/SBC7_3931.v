(* SBC7_3931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_00 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE1LG_---1LA_1RC0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LB_1RE1RG_---1RA_1LC0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_01 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE1LG_---1LA_1RC0LE_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LB_1RE1RG_---1RA_1LC0RE_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_02 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RE_1LE0LG_0RF1LA_1RC0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LE_1RE0RG_0LF1RA_1LC0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_03 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RE_1LE1LG_0RF1LA_1RC0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LE_1RE1RG_0LF1RA_1LC0RE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3931_04 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RF_1LE0RB_0LA0LD_1LG1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LF_1RE0LB_0RA0RD_1RG1LC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_05 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1LC_1LE0LG_1RD1LA_1LB0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1RC_1RE0RG_1LD1RA_1RB0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1LC_1LE0RA_---1LA_1LG0LE_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1RC_1RE0LA_---1RA_1RG0RE_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_07 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1LC_1LE1LG_1RD1LA_1LB0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1RC_1RE1RG_1LD1RA_1RB0RE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3931_08 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RB_0RE---_0LA1LF_0LG0LD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LB_0LE---_0RA1RF_0RG0RD_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_09 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RC_1LE0RB_---1LA_1LG0LE_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LC_1RE0LB_---1RA_1RG0RE_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3931_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RC_1LE0RB_---1LA_1LG0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD1LC_1RE0LB_---1RA_1RG0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3931_11 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RE_0LE0RA_1RF1LD_0LB0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3931_12 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_0LE---_0LF0RE_1LA1LD_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_3931_13 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD1RG_0LE---_0LF0RE_1LA1LD_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3931_14 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD---_1RE0LE_0RF0RB_0LG0LF_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.
