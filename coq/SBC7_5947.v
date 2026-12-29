(* SBC7_5947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5947_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RA_0LE0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LA_0RE0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5947_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RA_1RB0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LA_1LB0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5947_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RA_1RB0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LA_1LB0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5947_03 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RA_1RB1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LA_1LB1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5947_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RA_1RB1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LA_1LB1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5947_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RF_1RB0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LF_1LB0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5947_06 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RF_1RB0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LF_1LB0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5947_07 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RF_1RB1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LF_1LB1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5947_08 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_0LE0LG_1RF1RF_1RB1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_0RE0RG_1LF1LF_1LB1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5947_09 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_1RA0LE_1LC1RF_0LF0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5947_10 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_1RA0LF_1RB0RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_1LA0RF_1LB0LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5947_11 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_1RA0RE_0RF1LG_1LE0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_1LA0LE_0LF1RG_1RE0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5947_12 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LC_1RB0LF_1RB0RA_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RC_1LB0RF_1LB0LA_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5947_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD0LD_1LA0LF_1LE1RA_0RG1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD0RD_1RA0RF_1RE1LA_0LG1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5947_14 : ~halts (TM_from_str "1RB0RE_1LC0RE_1LD1LB_1LA0LG_1RD1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1RD1RB_1RA0RG_1LD1LF_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
