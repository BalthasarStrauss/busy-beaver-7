(* SBC7_4912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4912_00 : ~halts (TM_from_str "1RB0RA_1RC1RF_0LD1RA_1LE1RD_1LB0LD_---0RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4912_01 : ~halts (TM_from_str "1RB0RA_1RC1RF_0LD1RA_1LE1RD_1LB0LD_---0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4912_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_0LD1RA_1LE1RD_1LB0LD_---1RG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4912_03 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD---_1RE1LF_0RF0RA_0LG0RD_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4912_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LE_1LB---_1LG0LF_0RA1RE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4912_05 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD1LG_1LE---_1RF1LE_1LA0LC_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4912_06 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD1RA_1LE1RD_1LB0LD_---0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4912_07 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD1RA_1LE1RD_1LB0LD_---1RG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4912_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1LE1LD_1RB0LG_1LA0LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1RE1RD_1LB0RG_1RA0RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_4912_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1RE1LD_0RC0LB_0LG1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1LE1RD_0LC0RB_0RG1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_4912_10 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1RE1LD_0RE0LB_0LG1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1LE1RD_0LE0RB_0RG1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_4912_11 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1RE1LD_0RG0LB_0LG1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1LE1RD_0LG0RB_0RG1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_4912_12 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1RE1LD_1LA0LB_0LG1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1LE1RD_1RA0RB_0RG1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_4912_13 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1RE1LD_1LB0LB_0LG1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1LE1RD_1RB0RB_0RG1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_4912_14 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD---_1RE1LD_1LF0LB_0LG1LA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD---_1LE1RD_1RF0RB_0RG1RA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.
