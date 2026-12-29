(* SBC7_4008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4008_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF0LD_1LA---_1RB1LC_0LG0RA_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RF0RD_1RA---_1LB1RC_0RG0LA_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4008_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF0LD_1LA---_1RB1LC_0LG0RE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RF0RD_1RA---_1LB1RC_0RG0LE_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF0RD_0RB1LE_1RD1RC_1LA0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4008_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF1LD_1LA0RE_1RD0RE_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RF1RD_1RA0LE_1LD0LE_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4008_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LG0LD_1RE0LA_0RF0LB_0RB1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC0LG_0LC0RD_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC0RG_0RC0LD_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC0LG_0LC0RG_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC0RG_0RC0LG_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC0RD_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC0LD_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC0RG_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC0LG_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC1RB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC1LB_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC1RG_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC1LG_1RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_0LC1LG_0LC1RG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_0RC1RG_0RC1LG_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4008_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RA0LD_1LA---_1RB0LG_0LC0RG_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0LA0RD_1RA---_1LB0RG_0RC0LG_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
