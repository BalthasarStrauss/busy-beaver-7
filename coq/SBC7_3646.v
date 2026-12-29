(* SBC7_3646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3646_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_0RB0LE_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LA_0LB0RE_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3646_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_0RC0LE_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LA_0LC0RE_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3646_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_1LG1RA_1LF1LE_0LD0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LA_1RG1LA_1RF1RE_0RD0RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3646_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_1RB0LE_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LA_1LB0RE_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3646_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_1RC0LE_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LA_1LC0RE_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3646_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LF0LA_1LA0LG_0LD0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RF0RA_1RA0RG_0RD0RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3646_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LF0LA_1LA0LG_0LD1LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RF0RA_1RA0RG_0RD1RD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3646_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LF0LA_1LA1LG_0LD0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RF0RA_1RA1RG_0RD0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3646_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LF0LA_1LA1LG_0LD0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RF0RA_1RA1RG_0RD0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3646_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LF0LA_1LA1LG_0LD1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RF0RA_1RA1RG_0RD1RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3646_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LF0LA_1LA1LG_0LD1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RF0RA_1RA1RG_0RD1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3646_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_1RB0LE_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_1LB0RE_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_3646_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RE_0LE0LA_1RA1LF_0RG0LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_3646_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RE_0RD0LA_1RA1LF_0RG0LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3646_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_0LC0LA_1LA0LG_1LC0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_0RC0RA_1RA0RG_1RC0LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.
