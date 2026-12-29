(* SBC7_5913.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5913) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RF_1RC0LG_0RA0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LF_1LC0RG_0LA0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RF_1RC0LG_0RA0LC_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LF_1LC0RG_0LA0RC_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RF_1RC0LG_0RA0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LF_1LC0RG_0LA0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD0LE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD1LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD1RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1LE1RG_1RF0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_---0RD_1RE1LG_1LF0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5913_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LA1RD_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5913_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LA1RD_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5913_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LA1RD_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5913_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_---0LD_1RE0LG_0RF1LB_0LG1RD_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5913_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LA0LD_1LE1RG_1RB0LF_1LD1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RA0RD_1RE1LG_1LB0RF_1RD1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_5913_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LA1LD_1RB0LB_1LB0RF_0RC0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RA1RD_1LB0RB_1RB0LF_0LC0LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_5913_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LA1LD_1RB0LB_1LB0RF_0RC0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0RA1RD_1LB0RB_1RB0LF_0LC0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.
