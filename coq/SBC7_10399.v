(* SBC7_10399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10399_00 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RE0LD_1LB1LF_1RB0LC_---0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LE0RD_1RB1RF_1LB0RC_---0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10399_01 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RE0LD_1LB1LF_1RB0LC_---0RA_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LE0RD_1RB1RF_1LB0RC_---0LA_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10399_02 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RB0LD_1RC1LE_1LG0LF_---0LC_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LB0RD_1LC1RE_1RG0RF_---0RC_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10399_03 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RG0LD_1LE1LE_1LF0LC_1LB1RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_1LG0RD_1RE1RE_1RF0RC_1RB1LE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10399_04 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA0RD_0LA0LE_1RF---_0RB0LD_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA0LD_0RA0RE_1LF---_0LB0RD_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10399_05 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA1LD_0LE0LC_1LF---_1RA1RA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA1RD_0RE0RC_1RF---_1LA1LA_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10399_06 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA1LD_1RE0LC_0LC0RF_1LA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA1RD_1LE0RC_0RC0LF_1RA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10399_07 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA1LD_1RE0LC_0RF0RF_1LA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA1RD_1LE0RC_0LF0LF_1RA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10399_08 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA1LD_1RE0LC_1LD0RF_1LA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA1RD_1LE0RC_1RD0LF_1RA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10399_09 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA1LD_1RE0LC_1RA0RF_0LE0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA1RD_1LE0RC_1LA0LF_0RE0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10399_10 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LA1LD_1RE0LC_1RA0RF_1LA0RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RA1RD_1LE0RC_1LA0LF_1RA0LD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10399_11 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LD1LD_1LA1LE_0RF0LC_1LG1RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RD1RD_1RA1RE_0LF0RC_1RG1LF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10399_12 : ~halts (TM_from_str "1RB1LG_1LC1RB_0LE1RD_0LF0RB_1RB1LD_1LA0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0RE1LD_0RF0LB_1LB1RD_1RA0RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10399_13 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RG0RD_0LA0LE_1RF---_0RB0LD_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_0LG0LD_0RA0RE_1LF---_0LB0RD_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10399_14 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF1RD_0LA0RE_0RC0RB_0LD0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LB_1RF1LD_0RA0LE_0LC0LB_0RD0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.
