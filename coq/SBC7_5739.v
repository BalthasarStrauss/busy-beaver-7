(* SBC7_5739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5739_00 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5739_01 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE0LG_1RB0LF_1LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE0RG_1LB0RF_1RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5739_02 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE0LG_1RB0LF_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE0RG_1LB0RF_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5739_03 : ~halts (TM_from_str "1RB0RE_0LC0RA_0LE1RD_1LE0LG_1RB0LF_1LD0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0RE1LD_1RE0RG_1LB0RF_1RD0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5739_04 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RA1RD_1LE0LG_1RB0LF_1LD0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0LA1LD_1RE0RG_1LB0RF_1RD0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5739_05 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RA1RD_1LE0LG_1RB0LF_1LD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0LA1LD_1RE0RG_1LB0RF_1RD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5739_06 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RB1RD_1LE0LG_1RB0LF_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0LB1LD_1RE0RG_1LB0RF_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5739_07 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RB1RD_1LE0LG_1RB0LF_1LD1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0LB1LD_1RE0RG_1LB0RF_1RD1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5739_08 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RE1RD_1LE0LG_1RB0LF_1LD0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_0LE1LD_1RE0RG_1LB0RF_1RD0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_5739_09 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RF1LD_1LE1RA_1LB0LF_1RA0LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_5739_10 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RF1LD_1LE1RA_1LB0LF_1RA1LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_5739_11 : ~halts (TM_from_str "1RB0RE_0LC0RA_0RF1LD_1LE1RG_1LB0LF_1RA0LG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_5739_12 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LA0LD_1LC0RC_1RD1LF_1LG---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LA_1RA0RD_1RC0LC_1LD1RF_1RG---_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_5739_13 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD0RD_1RE0LB_0LF0RG_1RC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_5739_14 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LD1LD_1RA0LF_0RD0RA_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.
