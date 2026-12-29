(* SBC7_4088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4088) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_00 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LD1RA_---0RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RD1LA_---0LC_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_01 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_02 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_03 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_0LF1RA_---0RC_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_0RF1LA_---0LC_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_04 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1LE1RA_---0RC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1RE1LA_---0LC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_05 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1LE1RA_---0RC_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1RE1LA_---0LC_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_06 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1LE1RA_---0RC_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1RE1LA_---0LC_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_07 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1RG1RA_---0RC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1LG1LA_---0LC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4088_08 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RE0LD_1LB1LG_1RG1RA_---0RC_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1LE0RD_1RB1RG_1LG1LA_---0LC_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4088_09 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RG0LD_0LE0RA_0RF0RD_1LB---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4088_10 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LD0RD_1RE0LB_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4088_11 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LD1RD_1RE0LB_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4088_12 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LE1RD_1RA0RC_1LA0LD_0RB0LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4088_13 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LD0LB_0LE1RA_1RA0LG_---0RE_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0RD0RB_0RE1LA_1LA0RG_---0LE_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4088_14 : ~halts (TM_from_str "1RB0LF_1LC1LD_0LD1LB_1RE1LG_0RB0LF_0LD0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0RD1RB_1LE1RG_0LB0RF_0RD0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
