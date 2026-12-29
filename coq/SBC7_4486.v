(* SBC7_4486.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4486) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4486_00 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LD0RD_0LF1RE_0RC0LA_1RE0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RC_1RD0LD_0RF1LE_0LC0RA_1LE0LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4486_01 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LF1RD_1LE0RD_0RC0LF_1LA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RC_1RF1LD_1RE0LD_0LC0RF_1RA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4486_02 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LF1RD_1LE0RD_0RC0LF_1LA---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RC_1RF1LD_1RE0LD_0LC0RF_1RA---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4486_03 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LA0RD_1LF1RE_0RD0RF_0LB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RA0LD_1RF1LE_0LD0LF_0RB1LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4486_04 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LD1LB_1RE1LF_0RB0LF_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RD1RB_1LE1RF_0LB0RF_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_05 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_06 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_07 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RE1LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LE1RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_08 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF0RD_1RE0LE_0RB0LC_1RG1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RF0LD_1LE0RE_0LB0RC_1LG1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_09 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LG1LD_1RE0LE_0LA0RF_0RB0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RG1RD_1LE0RE_0RA0LF_0LB0LD_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_10 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_---0RF_1RB0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_---0LF_1LB0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_11 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_---0RF_1RB0RA_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_---0LF_1LB0LA_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_12 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_---0RF_1RB0RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_---0LF_1LB0LF_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_13 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_---0RF_1RB0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_---0LF_1LB0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4486_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_---0RF_1RB0RF_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_---0LF_1LB0LF_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
