(* SBC7_5159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5159_00 : ~halts (TM_from_str "1RB0RC_0LC0RC_0RD0RC_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5159_01 : ~halts (TM_from_str "1RB0RC_0LC0RC_0RD1LA_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5159_02 : ~halts (TM_from_str "1RB0RC_0LC0RC_0RD1LC_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5159_03 : ~halts (TM_from_str "1RB0RC_0LC0RC_0RD1LD_1RE0LE_0LG0RF_1RA---_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_5159_04 : ~halts (TM_from_str "1RB0RC_0LC0RC_0RE0LD_1LE1RD_1RF0LF_0LD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5159_05 : ~halts (TM_from_str "1RB0RC_0LC0RC_0RF0RD_0LE0RG_1LF1RE_1RD0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_5159_06 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF0LD_1LE0RC_1LC0LB_0RG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF0RD_1RE0LC_1RC0RB_0LG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5159_07 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF0LD_1LE0RC_1LC0LG_1LC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF0RD_1RE0LC_1RC0RG_1RC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5159_08 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF0LD_1LE1LF_0RD0LG_1LC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF0RD_1RE1RF_0LD0RG_1RC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5159_09 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF0LD_1LE1LG_1LC0LB_1LC0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF0RD_1RE1RG_1RC0RB_1RC0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5159_10 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF0LD_1LE1LG_1LC0LB_1LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF0RD_1RE1RG_1RC0RB_1RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5159_11 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF1RD_1LE0RA_1LF1LD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF1LD_1RE0LA_1RF1RD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5159_12 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RF1RD_1LE0RB_1LF1LD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LF1LD_1RE0LB_1RF1RD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5159_13 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RG0LD_1LE1LF_0RD0LB_1LC---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LC_1LG0RD_1RE1RF_0LD0RB_1RC---_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5159_14 : ~halts (TM_from_str "1RB0RC_0LC0RD_---0LD_1LE1RF_1LA0RG_0RE0RA_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
