(* SBC7_11050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11050_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_0RE0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_0LE0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11050_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_1LA0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_1RA0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11050_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_1LA0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_1RA0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11050_03 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_1LA0LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_1RA0RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11050_04 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_1LA0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_1RA0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11050_05 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_1LC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_1RC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11050_06 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_1LC0LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_1RC0RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11050_07 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_---0LE_1LF1LB_1LC0LG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_---0RE_1RF1RB_1RC0RG_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_11050_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RC1LD_---0LE_1LF1LG_1LA0RD_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LC1RD_---0RE_1RF1RG_1RA0LD_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11050_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RD1RC_1LD1LE_1LG1LF_---0LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LD1LC_1RD1RE_1RG1RF_---0RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11050_10 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RD1RC_1LE0LG_---1LF_1LG1LD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LD1LC_1RE0RG_---1RF_1RG1RD_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=011 d1a=01 *)
Lemma sbc7_11050_11 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RD1RC_1LE1LA_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LD1LC_1RE1RA_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=101 d1a=101 *)
Lemma sbc7_11050_12 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RD1RC_1LE1LC_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LD1LC_1RE1RC_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;0;1] [1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_11050_13 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RD1RC_1LE1RC_0LB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LD1LC_1RE1LC_0RB0RF_1RE1RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_11050_14 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RF1LD_1LE1RD_0LC0LC_0RG0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.
