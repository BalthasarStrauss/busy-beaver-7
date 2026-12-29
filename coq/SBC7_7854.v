(* SBC7_7854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7854_00 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LE_1LE0RF_0LA1RG_0LA0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RE_1RE0LF_0RA1LG_0RA0LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7854_01 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LE_1LE0RF_0LA1RG_0LA1LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RE_1RE0LF_0RA1LG_0RA1RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_02 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LE_1LE0RF_0LA1RG_0LA1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RE_1RE0LF_0RA1LG_0RA1LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7854_03 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LE_1LE0RF_0LA1RG_0LA1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RE_1RE0LF_0RA1LG_0RA1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_04 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_0LE1RC_0RF0LG_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_0RE1LC_0LF0RG_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_05 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_1LE0RE_0LA1LF_0RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_1RE0LE_0RA1RF_0LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_06 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_1LE0RE_0LA1RC_---0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_1RE0LE_0RA1LC_---0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_7854_07 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_1LE0RE_0LA1RC_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_1RE0LE_0RA1LC_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_08 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_1LE0RE_0LA1RC_0LA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_1RE0LE_0RA1LC_0RA1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_09 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_1LE0RE_0LA1RC_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_1RE0LE_0RA1LC_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7854_10 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LF_1LE1RC_0LA0RG_0LE0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RF_1RE1LC_0RA0LG_0RE0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_11 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LG_1LE0RE_0LA0LF_0RG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RG_1RE0LE_0RA0RF_0LG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_12 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LG_1LE0RE_0LA1LF_0RB---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RG_1RE0LE_0RA1RF_0LB---_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7854_13 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LG_1LE0RE_0LA1LF_0RB---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RG_1RE0LE_0RA1RF_0LB---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7854_14 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LG_1LE1LF_0LA0RC_1RC---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RG_1RE1RF_0RA0LC_1LC---_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
