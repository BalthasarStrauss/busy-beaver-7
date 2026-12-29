(* SBC7_4061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4061_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB0RE_0LC---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB0LE_0RC---_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4061_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB0RF_0LC1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB0LF_0RC1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4061_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB1LA_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB1RA_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4061_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB1LE_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB1RE_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4061_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA1LG_1RB1LG_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA1RG_1LB1RG_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_4061_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1RE1LD_1RF0LG_---1RA_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4061_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LA0RE_1RD0RE_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG1RD_1RA0LE_1LD0LE_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4061_07 : ~halts (TM_from_str "1RB0LF_1LC0RF_---0LD_1LE0RA_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---0RD_1RE0LA_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4061_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_---0LD_1LE0RF_1LA0LG_1RB1LF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---0RD_1RE0LF_1RA0RG_1LB1RF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4061_09 : ~halts (TM_from_str "1RB0LF_1LC0RF_---0RD_1LA0LE_1LA---_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---0LD_1RA0RE_1RA---_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4061_10 : ~halts (TM_from_str "1RB0LF_1LC0RF_---0RD_1LD0LE_1LA1RC_1LE0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---0LD_1RD0RE_1RA1LC_1RE0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_4061_11 : ~halts (TM_from_str "1RB0LF_1LC0RF_---0RD_1LD0LE_1LA1RC_1LE0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---0LD_1RD0RE_1RA1LC_1RE0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_4061_12 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_0LE0LE_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_0RE0RE_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_4061_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1LE0LE_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_1RE0RE_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_4061_14 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1RC0LE_1LF1LG_1RE1RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_1LC0RE_1RF1RG_1LE1LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.
