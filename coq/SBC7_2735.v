(* SBC7_2735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_2735_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LA_0RG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RA_0LG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LA_0RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RA_0LG0LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LA_1RG0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RA_1LG0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LA_1RG0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RA_1LG0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_2735_04 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LA_1RG0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RA_1LG0LA_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LD_0RG0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RD_0LG0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LD_0RG0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RD_0LG0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LD_0RG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RD_0LG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LD_1RG0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RD_1LG0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LD_1RG0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RD_1LG0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LD_1RG0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RD_1LG0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LD_1RG0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RD_1LG0LA_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LE_0RG0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RE_0LG0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LE_0RG0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RE_0LG0LA_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2735_14 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA0LC_1RB0RE_1RF1LE_0RG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA0RC_1LB0LE_1LF1RE_0LG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
