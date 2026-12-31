(* SBC7_10382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10382_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LA1LD_0RD1LE_1LA---_0RC1RB_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RA1RD_0LD1RE_1RA---_0LC1LB_0RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10382_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LA1LD_0RD1LE_1LA---_0RC1RB_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RA1RD_0LD1RE_1RA---_0LC1LB_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10382_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LA1LD_0RD1LE_1LA---_0RC1RB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RA1RD_0LD1RE_1RA---_0LC1LB_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10382_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LA1LD_0RD1LE_1LA---_0RC1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RA1RD_0LD1RE_1RA---_0LC1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10382_04 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LC_1LE0LC_0LF0LB_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RC_1RE0RC_0RF0RB_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10382_05 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE0LF_1LF1LA_0RA0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE0RF_1RF1RA_0LA0RB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10382_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE0LF_1LF1LA_0RA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE0RF_1RF1RA_0LA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10382_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE0LF_1LF1LA_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE0RF_1RF1RA_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10382_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE0LF_1LF1LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE0RF_1RF1RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10382_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE0RB_1LF1LA_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE0LB_1RF1RA_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10382_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE0RB_1LF1LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE0LB_1RF1RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10382_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE1RB_1LF1LA_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE1LB_1RF1RA_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10382_12 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD0LD_0LE1RB_1LF1LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD0RD_0RE1LB_1RF1RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10382_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD1LD_0LE0RG_1LF0LD_0RA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD1RD_0RE0LG_1RF0RD_0LA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10382_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LE0LD_0LC0LF_1LA1RE_0RE---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LF_0RE0RD_0RC0RF_1RA1LE_0LE---_1LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
