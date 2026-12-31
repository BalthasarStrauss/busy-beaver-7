(* SBC7_10029.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10029) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10029_00 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LA1LD_1LA---_0LA1RF_0LC0RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_1RA1RD_1RA---_0RA1LF_0RC0LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10029_01 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LA1LD_1LA---_1LB1RF_0LC0RG_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_1RA1RD_1RA---_1RB1LF_0RC0LG_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10029_02 : ~halts (TM_from_str "1RB1LF_1LC1LE_1LD0LC_0LE0LG_1RA1RF_1RB0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RE_1RD0RC_0RE0RG_1LA1LF_1LB0LE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10029_03 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RD0LB_0LE0RA_1RA1RF_---0RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10029_04 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LA0LG_1RA1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RA0RG_1LA1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10029_05 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LA0LG_1RB1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RA0RG_1LB1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10029_06 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LA0LG_1RD0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RA0RG_1LD0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10029_07 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LA0LG_1RD0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RA0RG_1LD0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10029_08 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LA0LG_1RD1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RA0RG_1LD1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10029_09 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LA0LG_1RF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RA0RG_1LF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10029_10 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LF0LG_1RA1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RF0RG_1LA1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10029_11 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LF0LG_1RB1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RF0RG_1LB1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10029_12 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LF0LG_1RD0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RF0RG_1LD0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10029_13 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LF0LG_1RD0RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RF0RG_1LD0LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10029_14 : ~halts (TM_from_str "1RB1LF_1LC1LF_---0LD_1LE0RA_1LF0LG_1RD1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RF_---0RD_1RE0LA_1RF0RG_1LD1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
