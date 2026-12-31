(* SBC7_11334.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11334) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11334_00 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC0LA_1LF1LC_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC0RA_1RF1RC_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11334_01 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC0LE_1LF0RF_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC0RE_1RF0LF_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111110 d1a=11111 *)
Lemma sbc7_11334_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC0LE_1LF1LC_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC0RE_1RF1RC_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11334_03 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC0RC_1LF0RF_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC0LC_1RF0LF_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11334_04 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_0RC0RC_1LF1LC_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_0LC0LC_1RF1RC_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11334_05 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_1LA0RC_1LF0RF_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_1RA0LC_1RF0LF_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11334_06 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_1LA0RC_1LF1LC_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_1RA0LC_1RF1RC_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_11334_07 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE0RA_1LE0RC_1LF1LC_0LB1LE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LE0LA_1RE0LC_1RF1RC_0RB1RE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11334_08 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE1LD_0LB0RC_0RD0RF_1RA0RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11334_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RE1LD_0LB0RC_0RD0RF_1RA0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11334_10 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LD_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RD_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11334_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LD_0LA1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RD_0RA1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11334_12 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LD_0LF1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RD_0RF1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11334_13 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LD_1LE0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RD_1RE0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11334_14 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RF0RA_1LE0RC_1LB1LD_1LE1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RG_1LF0LA_1RE0LC_1RB1RD_1RE1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
