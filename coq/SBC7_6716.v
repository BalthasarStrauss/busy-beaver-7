(* SBC7_6716.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6716) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6716_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6716_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LE0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RE0RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6716_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LE0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RE0RA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6716_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LE0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RE0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6716_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_0LE0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_0RE0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6716_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_1RB0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_1LB0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6716_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_1RB0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_1LB0RA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6716_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_1RB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_1LB0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6716_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RA_1RB0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LA_1LB0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6716_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_0LE0LF_1RF1RF_1RB0LA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_0RE0RF_1LF1LF_1LB0RA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6716_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6716_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6716_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_1LA0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_1RA0LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6716_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_1LF0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_1RF0LA_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6716_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1RB0LE_1LC1RF_1LF0RA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_1LB0RE_1RC1LF_1RF0LA_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
