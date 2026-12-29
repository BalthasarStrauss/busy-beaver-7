(* SBC7_2192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2192_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD---_0RE1LA_1LF1RD_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD---_0LE1RA_1RF1LD_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2192_01 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD---_0RE1LA_1LF1RD_0LB1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD---_0LE1RA_1RF1LD_0RB1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2192_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LG_0RE0RF_1LF1RD_0LB1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RG_0LE0LF_1RF1LD_0RB1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2192_03 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LG_0RE1LA_1LF1RD_0LB1RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RG_0LE1RA_1RF1LD_0RB1LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2192_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0RG_0RE1LD_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0LG_0LE1RD_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2192_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0RG_0RE1RC_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0LG_0LE1LC_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2192_06 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD1LA_0RE1LD_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD1RA_0LE1RD_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2192_07 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD1LD_0RE0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD1RD_0LE0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2192_08 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD1LD_1LC0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD1RD_1RC0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_2192_09 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1LB0LG_0RF1RF_1LF0RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD---_1RB0RG_0LF1LF_1RF0LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_2192_10 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1RE1LB_0RF0LD_1RF0RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD---_1LE1RB_0LF0RD_1LF0LG_1LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2192_11 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0LF_1RB0RE_1LE1RD_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0RF_1LB0LE_1RE1LD_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2192_12 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0LF_1RB0RE_1RD1RD_1LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0RF_1LB0LE_1LD1LD_1RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2192_13 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0LG_1LA0LE_0LA1RF_1RB0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0RG_1RA0RE_0RA1LF_1LB0LF_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2192_14 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0RA_1LA0LE_0LA1RF_---0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD0LA_1RA0RE_0RA1LF_---0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
