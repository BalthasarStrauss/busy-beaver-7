(* SBC7_11781.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11781) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11781_00 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LC_1RA0LB_1LC0LF_---0RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RC_1LA0RB_1RC0RF_---0LD_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11781_01 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LC_1RA0LB_1LC0LF_---0RD_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RC_1LA0RB_1RC0RF_---0LD_0LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11781_02 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LC_1RA0LB_1LC0LF_---0RD_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RC_1LA0RB_1RC0RF_---0LD_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11781_03 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LC_1RA0LB_1LC0LF_---0RD_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RC_1LA0RB_1RC0RF_---0LD_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11781_04 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LC_1RA0LB_1LC0LF_---0RD_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RC_1LA0RB_1RC0RF_---0LD_1LG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11781_05 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LD_0RE---_1LF0RA_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RD_0LE---_1RF0LA_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11781_06 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LD_0RE---_1RF0RA_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RD_0LE---_1LF0LA_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11781_07 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LF0LD_0RE---_1LC0RA_1RE1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RF0RD_0LE---_1RC0LA_1LE1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11781_08 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LF0LD_0RE---_1LC0RA_1RE1LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RF0RD_0LE---_1RC0LA_1LE1RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_11781_09 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LG0LD_0LE1LE_1RA0RF_1RE0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11781_10 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA1LD_1LB0LD_0LD1RF_0LF0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA1RD_1RB0RD_0RD1LF_0RF0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11781_11 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA1LD_1RE0LF_0LF0RC_1LB0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA1RD_1LE0RF_0RF0LC_1RB0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_11781_12 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA1LD_1RE0LF_0LF0RC_1LB0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA1RD_1LE0RF_0RF0LC_1RB0RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11781_13 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RE0LD_1LB1RF_0LD0RA_1LE---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1LE0RD_1RB1LF_0RD0LA_1RE---_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101 d1=111 d1a=- *)
Lemma sbc7_11781_14 : ~halts (TM_from_str "1RB1RE_1LC1RA_---0LD_1RE1LF_1LD0RG_0LE1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_---0RD_1LE1RF_1RD0LG_0RE1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.
