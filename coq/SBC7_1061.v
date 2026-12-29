(* SBC7_1061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1061_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LD1LF_1LD0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1061_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LD1LF_1LD0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1061_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LD1RF_0LF1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1061_03 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB1LE_0RG0RF_1LC0LF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1061_04 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RF0LE_1LA1LC_1RC1RD_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1061_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RC_0LF1LE_0RG0LD_1LA0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LC_0RF1RE_0LG0RD_1RA0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1061_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RC_0LF1LE_0RG0LD_1LA0RA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LC_0RF1RE_0LG0RD_1RA0LA_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1061_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RC_0LF1LE_0RG0LD_1LA0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LC_0RF1RE_0LG0RD_1RA0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1061_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RC_0LF1LE_0RG0LD_1LA0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LC_0RF1RE_0LG0RD_1RA0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1061_09 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RC_0LG0LE_1LD1RF_1LF0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LC_0RG0RE_1RD1LF_1RF0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_1061_10 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LG_0LE0RA_1RF1LF_1RG1LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RG_0RE0LA_1LF1RF_1LG1RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_1061_11 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LE_1LA1LE_0RF0LC_1RG0RE_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_1061_12 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LF_1RA1LE_0RF0LC_1RG0LC_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1061_13 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0RG_0RG0LE_0LF1LA_1RD1LC_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_0RD0LG_0LG0RE_0RF1RA_1LD1RC_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1061_14 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LA_1RF1LC_0RG0LF_0RB0LF_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
