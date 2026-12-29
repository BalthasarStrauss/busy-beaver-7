(* SBC7_2304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_---0LD_1LE1LF_1RB1LG_1RD0RE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_---0RD_1RE1RF_1LB1RG_1LD0LE_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_2304_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA0LD_1RE1LB_0RF1LF_0RB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA0RD_1LE1RB_0LF1RF_0LB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_2304_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA0LD_1RE1LB_0RF1LG_0RB0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA0RD_1LE1RB_0LF1RG_0LB0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2304_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LD_1RE1LF_0RB0LG_0LA0LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RD_1LE1RF_0LB0RG_0RA0RE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LD_1RE1LF_0RB0LG_0LA1LE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RD_1LE1RF_0LB0RG_0RA1RE_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LD_1RE1LF_0RB1LG_0LA0LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RD_1LE1RF_0LB1RG_0RA0RE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LD_1RE1LF_0RB1LG_0LA1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RD_1LE1RF_0LB1RG_0RA1RE_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2304_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LD_1RE1LF_0RB1LG_0LA1LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RD_1LE1RF_0LB1RG_0RA1RE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2304_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0RA_1LA1LF_0RB1RE_0LG1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0LA_1RA1RF_0LB1LE_0RG1RD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_09 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB0LF_---0RD_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB0RF_---0LD_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_10 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB0LF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB0RF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB1LF_---0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB1RF_---0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB1LF_---0RB_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB1RF_---0LB_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB1LF_---0RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB1RF_---0LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2304_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB1LF_---0RG_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB1RF_---0LG_0RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
