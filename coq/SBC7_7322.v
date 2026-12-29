(* SBC7_7322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7322_00 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LE0RD_1RG0RB_0LF---_1LG0LE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RE0LD_1LG0LB_0RF---_1RG0RE_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7322_01 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_0RE0RE_0RB1RB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_0LE0LE_0LB1LB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7322_02 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_0RG0RE_0RB1RB_0LA0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_0LG0LE_0LB1LB_0RA0RC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7322_03 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_1LG0RE_0RB1RB_0LA0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_1RG0LE_0LB1LB_0RA0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7322_04 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_1RB0RE_0RB1RB_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_1LB0LE_0LB1LB_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_7322_05 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_1RF0RE_0RB0RG_0LA0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_1LF0LE_0LB0LG_0RA0RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7322_06 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LF1RD_1RG0RE_0RB1RB_0LA0LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RF1LD_1LG0LE_0LB1LB_0RA0RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7322_07 : ~halts (TM_from_str "1RB1LB_1LC1LD_0LG1RD_0LA0RE_1LE0RF_---1RA_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0RG1LD_0RA0LE_1RE0LF_---1LA_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7322_08 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RD0RD_0LG1RE_1LF0RA_1LB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LD0LD_0RG1LE_1RF0LA_1RB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7322_09 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RD0RD_0LG1RE_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LD0LD_0RG1LE_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7322_10 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0LD_0RD1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0RD_0LD1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7322_11 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0LF1RE_1LB0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0RF1LE_1RB0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7322_12 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0LF1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0RF1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7322_13 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0RC1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0LC1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7322_14 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RF0RD_0RD1RE_1LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1RD_0LF0LD_0LD1LE_1RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
