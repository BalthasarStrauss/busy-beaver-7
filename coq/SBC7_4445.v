(* SBC7_4445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RA0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LA0LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RE_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LE_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LE_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RE_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LE_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RA_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LA_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RA_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LA_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LG_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4445_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_1LF1LE_0RG0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_1RF1RE_0LG0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
