(* SBC7_5921.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5921) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LD_0RG0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RD_0LG0LD_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LD_0RG0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RD_0LG0LD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LD_0RG0RD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RD_0LG0LD_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LD_1RG0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RD_1LG0LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LD_1RG0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RD_1LG0LD_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5921_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LD_1RG0RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RD_1LG0LD_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_0RG0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_0LG0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_0RG0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_0LG0LD_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_0RG0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_0LG0LD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_1RG0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_1LG0LD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_1RG0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_1LG0LD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_1RG0RD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_1LG0LD_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_1RG0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_1LG0LD_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LF_0RG0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RF_0LG0LD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5921_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LF_1RG1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RF_1LG1RA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
