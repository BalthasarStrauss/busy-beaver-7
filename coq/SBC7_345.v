(* SBC7_345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_00 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0LA_0RC0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0RA_0LC0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_01 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0LA_1LB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0RA_1RB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0LA_1LC0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0RA_1RC0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_345_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0LA_1LG0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0RA_1RG0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0LA_1RD0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0RA_1LD0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_05 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF0RC_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF0LC_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_06 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_0LA0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_0RA0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_07 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_0LB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_0RB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_08 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_0RC0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_0LC0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_09 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_0RE0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_0LE0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_10 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_1LB0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_1RB0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_11 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_1LB0LG_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_1RB0RG_0RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_12 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_1LD0LG_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_1RD0RG_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_13 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_1LG0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_1RG0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_345_14 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LA_1LB0RC_1LF1LC_1RD0LG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RA_1RB0LC_1RF1RC_1LD0RG_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
