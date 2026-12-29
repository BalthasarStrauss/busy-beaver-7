(* SBC7_4090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4090_00 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RE0RD_1LF1RC_1LA1LG_1LB1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0LE0LD_1RF1LC_1RA1RG_1RB1RE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_4090_01 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RE0RD_1LF1RC_1LA1LG_1LB1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0LE0LD_1RF1LC_1RA1RG_1RB1RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4090_02 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RG1LA_1RC0LE_0RD0LC_1RC---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_0LG1RA_1LC0RE_0LD0RC_1LC---_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4090_03 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LC_1LA1RE_1RB0RE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RC_1RA1LE_1LB0LE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4090_04 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LC_1LE1RE_1RB0RE_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RC_1RE1LE_1LB0LE_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4090_05 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LC_1RB1RE_---0RF_1LC1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RC_1LB1LE_---0LF_1RC1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4090_06 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LD_1LA1RE_---0RF_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RD_1RA1LE_---0LF_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4090_07 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA1LB_---1RE_0LF0RD_0LG0RA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA1RB_---1LE_0RF0LD_0RG0LA_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4090_08 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LE0RD_1LF1RE_0RD0RF_0LB1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RE0LD_1RF1LE_0LD0LF_0RB1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4090_09 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LF0LD_1LE0RA_1RD0LG_0RD---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RD_1RF0RD_1RE0LA_1LD0RG_0LD---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_4090_10 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RD0LB_0LA0RE_1RA1RF_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;0;1;0] [0;1;0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4090_11 : ~halts (TM_from_str "1RB0LF_1LC1LE_---0LD_1RA1LG_0LA1RA_0LD0RD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_---0RD_1LA1RG_0RA1LA_0RD0LD_0LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4090_12 : ~halts (TM_from_str "1RB0LF_1LC1LE_0LE0LD_1LB1LG_1RA0RB_0LD0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0RE0RD_1RB1RG_1LA0LB_0RD0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4090_13 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RB0LD_1LA---_1LA1RF_0LC0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LB0RD_1RA---_1RA1LF_0RC0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4090_14 : ~halts (TM_from_str "1RB0LF_1LC1LE_0RC0LD_1RA1LG_---1RA_0LD0RD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RE_0LC0RD_1LA1RG_---1LA_0RD0LD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
