(* SBC7_10582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10582_00 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RA_1LE0LD_0LF1LF_1RG0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LA_1RE0RD_0RF1RF_1LG0RC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10582_01 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RA_1LE0LD_0LF1LG_1RB0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LA_1RE0RD_0RF1RG_1LB0RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10582_02 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RC_1LA1LE_---0RB_0LG0RB_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LC_1RA1RE_---0LB_0RG0LB_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10582_03 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RF_0LA0LE_1RF1LD_0RD0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10582_04 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RF_0LA0LE_1RF1LD_0RD1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10582_05 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RG_1LA0LE_1LC0LD_---0RB_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0LG_1RA0RE_1RC0RD_---0LB_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10582_06 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1RE_0LC---_0LB0RG_0LA1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 1%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10582_07 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD1RF_0LE---_0LA1LE_0RG0LC_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=101110 d1a=- *)
Lemma sbc7_10582_08 : ~halts (TM_from_str "1RB1RA_1RC0LG_0LC0RD_1RE---_1LF0RF_0RA0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [1;0;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;1;0] [1;0;0;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10582_09 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RA_1LE0LD_0LF1LG_1RB0LC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LA_1RE0RD_0RF1RG_1LB0RC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10582_10 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RA_1LE0LD_1LF1LG_0RF0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LA_1RE0RD_1RF1RG_0LF0RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10582_11 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RA_1LF0LE_---0LD_0LG1LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LA_1RF0RE_---0RD_0RG1RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10582_12 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RC_1LA0LE_---0LF_1LC1LG_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LC_1RA0RE_---0RF_1RC1RG_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10582_13 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RE_---0LE_0RF1LF_0LA0LG_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10582_14 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RF_1RC0LE_1LC0LD_1LA0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LF_1LC0RE_1RC0RD_1RA0LB_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.
