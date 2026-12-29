(* SBC7_7869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_7869_00 : ~halts (TM_from_str "1RB1LD_0LC1LF_0LD1LB_0RE0LA_1LA---_1RG0RF_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_0RD1RB_0LE0RA_1RA---_1LG0LF_1LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7869_01 : ~halts (TM_from_str "1RB1LD_0LC1LF_0RD1RC_1LE1RB_0LA0RG_0LE0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_0LD1LC_1RE1LB_0RA0LG_0RE0LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7869_02 : ~halts (TM_from_str "1RB1LD_0LC1LF_0RD1RC_1LE1RB_0LA0RG_0LE0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_0LD1LC_1RE1LB_0RA0LG_0RE0LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7869_03 : ~halts (TM_from_str "1RB1LD_0LC1LF_0RD1RC_1LE1RB_0LA1RF_---0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_0LD1LC_1RE1LB_0RA1LF_---0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7869_04 : ~halts (TM_from_str "1RB1LD_0LC1LF_1LD0RD_1RE0LF_1LB0RF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_1RD0LD_1LE0RF_1RB0LF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_7869_05 : ~halts (TM_from_str "1RB1LD_0LC1LF_1LG0LD_1LE0RA_1RF1LB_---0RG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RF_1RG0RD_1RE0LA_1LF1RB_---0LG_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7869_06 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7869_07 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7869_08 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RD_1RC1LB_1LG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LD_1LC1RB_1RG0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7869_09 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7869_10 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7869_11 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LG1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RG1RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7869_12 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LG1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RG1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7869_13 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7869_14 : ~halts (TM_from_str "1RB1LD_0LC1LG_0RF0LD_0LE0RG_1RC1LB_1LG0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1RG_0LF0RD_0RE0LG_1LC1RB_1RG0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
