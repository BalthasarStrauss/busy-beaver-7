(* SBC7_6466.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6466) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6466_00 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB---_0LF1LE_0LD0LD_1RF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_6466_01 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0LG_1LG1RE_---0RA_0RB1RE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0RG_1RG1LE_---0LA_0LB1LE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=10 d1a=11 *)
Lemma sbc7_6466_02 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RE_1LB0LA_1RA0RC_1RG---_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=10 d1a=11 *)
Lemma sbc7_6466_03 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RE_1LB0LA_1RA0RC_1RG---_0LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_6466_04 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RF_0LG1LE_0LC0LB_1RA0LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LF_0RG1RE_0RC0RB_1LA0RA_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_6466_05 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RF_0LG1LE_0LC0LB_1RA0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LF_0RG1RE_0RC0RB_1LA0RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_6466_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RF_0LG1LE_0LC0LB_1RA0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LF_0RG1RE_0RC0RB_1LA0RA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_6466_07 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RF_1LG1LE_0LC0LB_1RA0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LF_1RG1RE_0RC0RB_1LA0RA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6466_08 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1LA_---0LE_0LC0LG_0RG1RA_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1RA_---0RE_0RC0RG_0LG1LA_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6466_09 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RC_0LC1LE_0RA0LB_0LA1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LC_0RC1RE_0LA0RB_0RA1LG_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6466_10 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB1RC_0LC1LE_0RA0LB_1LB1RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB1LC_0RC1RE_0LA0RB_1RB1LG_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6466_11 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD---_0LF1LE_0LD0LD_1RF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_6466_12 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD---_1LG0LE_1LF1LF_1RA0RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD---_1RG0RE_1RF1RF_1LA0LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6466_13 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD1RE_0LE0LE_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6466_14 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD1RE_0LE0RB_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
