(* SBC7_3522.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3522) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3522_00 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3522_01 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3522_02 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3522_03 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RD1LA_1RE1RG_0LF0RA_1LA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3522_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LD1RD_1LA0RG_1LF---_1LC0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1RD1LD_1RA0LG_1RF---_1RC0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3522_05 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LD1RD_1LA1RB_1LF0RA_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1RD1LD_1RA1LB_1RF0LA_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3522_06 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LE0RD_1LA0LA_0LF1RG_0RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1RE0LD_1RA0RA_0RF1LG_0LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3522_07 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LE0RD_1LA0RD_0LF1RG_0RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1RE0LD_1RA0LD_0RF1LG_0LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3522_08 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LE0RD_1LA0RE_0LF1RG_0RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1RE0LD_1RA0LE_0RF1LG_0LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3522_09 : ~halts (TM_from_str "1RB0LE_1LB0RC_1LE1RD_0RC1LB_0LF1RG_1RD1LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1RE1LD_0LC1RB_0RF1LG_1LD1RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3522_10 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RB1RD_1LA0RA_1LF---_0LG0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1LB1LD_1RA0LA_1RF---_0RG0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3522_11 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RB1RD_1LA0RA_1LF---_0LG0LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1LB1LD_1RA0LA_1RF---_0RG0RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3522_12 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RB1RD_1LA0RA_1LF---_1RF0LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1LB1LD_1RA0LA_1RF---_1LF0RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3522_13 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RD1LD_0LE0RC_0LF0RA_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1LD1RD_0RE0LC_0RF0LA_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3522_14 : ~halts (TM_from_str "1RB0LE_1LB0RC_1RF1LD_1LE1LC_0LC1RG_0RD0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_1LF1RD_1RE1RC_0RC1LG_0LD0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
