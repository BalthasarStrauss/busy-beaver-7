(* SBC7_3609.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3609) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3609_00 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA0RD_1RC1RD_1LF1LC_---0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_1RA0LD_1LC1LD_1RF1RC_---0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3609_01 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LE1RD_0LE0RC_1LF0RA_0LA1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_1RE1LD_0RE0LC_1RF0LA_0RA1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3609_02 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RA0LD_1RE0LA_1RB0RF_0RE0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3609_03 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RE0LD_1RE0LA_1RB0LF_---0RG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3609_04 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RF1LD_1LE0RB_0LC1RG_0RD0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_1LF1RD_1RE0LB_0RC1LG_0LD0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3609_05 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RF1LD_1LE0RE_0LC1RG_0RD---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RF_1LF1RD_1RE0LE_0RC1LG_0LD---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3609_06 : ~halts (TM_from_str "1RB0LE_1LC1LG_0LA0LD_0RE0LB_1RF0RA_1LD1RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0RA0RD_0LE0RB_1LF0LA_1RD1LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3609_07 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RC1RD_1LA0RB_1LF0RA_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0LC1LD_1RA0LB_1RF0LA_0RA0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3609_08 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RD0LB_1LE0RE_0LF1RC_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3609_09 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RG0RD_---1LE_0LF0RF_1RC1LG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_0LG0LD_---1RE_0RF0LF_1LC1RG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_3609_10 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RF1LD_1RA0RG_---0LB_0RA0RD_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3609_11 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD0RD_0LF1LE_0RC0LD_1RE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD0LD_0RF1RE_0LC0RD_1LE1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3609_12 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LE0RD_1RC0RD_1LF0LE_1RC0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RE0LD_1LC0LD_1RF0RE_1LC0RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3609_13 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LE0RD_1RC0RD_1LF0LE_1RD0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RE0LD_1LC0LD_1RF0RE_1LD0RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3609_14 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LE1RD_0LA0RB_1LD1LF_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LA_1RE1LD_0RA0LB_1RD1RF_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.
