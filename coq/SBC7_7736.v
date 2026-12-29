(* SBC7_7736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_7736_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB---_1RB1LE_1RF0LB_0RD0RG_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB---_1LB1RE_1LF0RB_0LD0LG_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7736_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_---0RE_0RF1RE_1LB1LF_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_---0LE_0LF1LE_1RB1RF_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7736_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_1LE0RB_1RF0LB_0RD0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_1RE0LB_1LF0RB_0LD0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_7736_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_1LE1LE_1RF0LB_0RD0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_1RE1RE_1LF0RB_0LD0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_7736_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RD_0LG0LE_1RF---_0RC1LA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LD_0RG0RE_1LF---_0LC1RA_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_7736_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RD_0LG0LE_1RF---_0RC1LF_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LD_0RG0RE_1LF---_0LC1RF_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7736_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_0RA0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_0LA0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7736_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_0RA0LG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_0LA0RG_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7736_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_0RA0LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_0LA0RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7736_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_0RA0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_0LA0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7736_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_0RA0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_0LA0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7736_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LF_---0RE_0RC1RE_1LB0LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RF_---0LE_0LC1LE_1RB0RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7736_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG1LE_1RA---_0RD0RC_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG1RE_1LA---_0LD0LC_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7736_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG1LE_1RA---_0RD0RC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG1RE_1LA---_0LD0LC_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_7736_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1RF_1LG1LE_1RA---_0RD0RC_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1LF_1RG1RE_1LA---_0LD0LC_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
