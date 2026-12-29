(* SBC7_4654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4654_00 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RF_1LA0LE_1RB0LD_1RG---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4654_01 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RG_1RA0LE_1RB0LF_1LA0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4654_02 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RG_1RA0LE_1RB0LF_1LA0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4654_03 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RG_1RA0LE_1RB0LF_1LA0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4654_04 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RG_1RA0LE_1RB0LF_1LA0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4654_05 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RG_1RA1LE_0RB1RF_1LA0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4654_06 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA0RG_1RA1LE_1RA1RF_1LA0LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4654_07 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_0RF0LE_0LA1LE_0RG1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_0LF0RE_0RA1RE_0LG1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4654_08 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_0RF0LE_0LA1LE_1RG1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_0LF0RE_0RA1RE_1LG1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4654_09 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_0RF0LE_0LA1LE_1RG1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_0LF0RE_0RA1RE_1LG1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4654_10 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_1RF0LE_0LA1LE_0RG0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_1LF0RE_0RA1RE_0LG0RA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4654_11 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_1RF0LE_0LA1LE_1RG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_1LF0RE_0RA1RE_1LG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4654_12 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RD_1RF0LE_0LA1LE_1RG0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LD_1LF0RE_0RA1RE_1LG0RA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1101 d1a=01 *)
Lemma sbc7_4654_13 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LA1RF_---0LE_0LA1LE_1RG1RG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RA1LF_---0RE_0RA1RE_1LG1LG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4654_14 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_0RF0LE_0LA1LE_0RG1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_0LF0RE_0RA1RE_0LG1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
