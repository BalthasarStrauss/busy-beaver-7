(* SBC7_5237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5237_00 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LA_1LF0LD_1LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RA_1RF0RD_1RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5237_01 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LA_1LF0LD_1RD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RA_1RF0RD_1LD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5237_02 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LG_1LF0LD_0LA1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RG_1RF0RD_0RA1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_5237_03 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LG_1LF0LD_0LG1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RG_1RF0RD_0RG1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5237_04 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LG_1LF0LD_0RC1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RG_1RF0RD_0LC1RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5237_05 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RB_1LE1LG_1LF0LD_0RC1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LB_1RE1RG_1RF0RD_0LC1RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5237_06 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RF_0LE0RA_0LF---_1RA0LG_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_5237_07 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RF_0LE0RA_0LF---_1RA0LG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5237_08 : ~halts (TM_from_str "1RB0RC_1LB0RA_1RD0RE_1LE0LF_1RA1RD_---0LG_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5237_09 : ~halts (TM_from_str "1RB0RC_1LB0RC_0LA0RD_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5237_10 : ~halts (TM_from_str "1RB0RC_1LB0RC_0RD0RD_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5237_11 : ~halts (TM_from_str "1RB0RC_1LB0RC_0RD1LC_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5237_12 : ~halts (TM_from_str "1RB0RC_1LB0RC_0RE0LD_1LE1RD_1RF0LF_0LD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5237_13 : ~halts (TM_from_str "1RB0RC_1LB0RC_0RF0LD_0LE0RG_1LF1LC_1RD1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5237_14 : ~halts (TM_from_str "1RB0RC_1LB0RC_0RF0LD_0LE0RG_1LF1RE_1RD0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
