(* SBC7_7391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7391_00 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LG_0LF0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RG_0RF0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7391_01 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LG_0LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RG_0RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7391_02 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LG_0LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RG_0RF0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7391_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LG_0LF0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RG_0RF0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7391_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LG_0LF0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RG_0RF0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7391_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LG_0LF0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RG_0RF0LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7391_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LD_1LE1RF_1LC0LG_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RD_1RE1LF_1RC0RG_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0RA_0RF1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0LA_0LF1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0RA_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0LA_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0RA_1LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0LA_1RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0RC_0RF1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0LC_0LF1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0RC_1LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0LC_1RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF0RC_1LC1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF0LC_1RC1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF1LG_0RE0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF1RG_0LE0RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7391_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RB0LE_1LE0RA_1LF1LG_0RE1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_1LB0RE_1RE0LA_1RF1RG_0LE1RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
