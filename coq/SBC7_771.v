(* SBC7_771.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 771) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_771_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RE0LC_0LF0RA_1RA1LD_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_771_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RE0LC_0LF0RA_1RA1LD_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_771_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1RE0LD_0LF0RA_1RA1LD_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_771_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1RE1RB_0LF1RE_0LD1RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_771_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LD_1LE1LF_1RD1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RD_1RE1RF_1LD1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_771_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LD_1LE1LF_1RD1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RD_1RE1RF_1LD1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_771_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LD_1LE1LF_1RE1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RD_1RE1RF_1LE1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_771_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LF1LE_0RG0LD_1LA0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RF1RE_0LG0RD_1RA0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_771_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LF1LE_0RG0LD_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RF1RE_0LG0RD_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_771_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LF1LE_1LD0LD_1LG0RA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RF1RE_1RD0RD_1RG0LA_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_771_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LF1LE_1LG0LD_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RF1RE_1RG0RD_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_771_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0LF1LE_1RB0LD_0RA0LC_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0RF1RE_1LB0RD_0LA0RC_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_771_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_0RG1LE_1LF0LF_1LB1LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_0LG1RE_1RF0RF_1RB1RE_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_771_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1LF1LE_0RF0LD_1LE1LA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1RF1RE_0LF0RD_1RE1RA_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_771_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1LF1LE_0RF0LD_1LE1LA_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1RF1RE_0LF0RD_1RE1RA_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
