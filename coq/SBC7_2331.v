(* SBC7_2331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2331_00 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1RF_0LE1LD_1RE1RA_0RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_2331_01 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LB1RF_1RG1LE_0RA0LC_0RD---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2331_02 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD0RG_1LE0RB_1LA0LF_1RB1LE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_2331_03 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD0RG_1LE1RA_1RD0LF_1LD0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1LD0LG_1RE1LA_1LD0RF_1RD0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_2331_04 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD0RG_1LE1RA_1RD0LF_1LD0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1LD0LG_1RE1LA_1LD0RF_1RD0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_2331_05 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1LA_1RE0LA_1LA1RF_1RG---_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2331_06 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1LF_0RE0RG_1LF1RA_0LC1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2331_07 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1RG_1LE0RB_1LA0LF_1RB1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2331_08 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LC1RD_1RE---_1LF0RB_1LA0LG_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2331_09 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RE_0LA1LB_1LA1RF_0RG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD0LE_0RA1RB_1RA1LF_0LG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2331_10 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RF_1LB0RE_0RC1RG_1RD1LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2331_11 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RG_1LE1LB_0RF0RB_1LC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD0LG_1RE1RB_0LF0LB_1RC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2331_12 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RG_1LE1LB_1RF0RB_1LF0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD0LG_1RE1RB_1LF0LB_1RF0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2331_13 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RG_1LF1LB_1RD0RB_1RF0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD0LG_1RF1RB_1LD0LB_1LF0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2331_14 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD1RF_0LA1LB_1LA1RF_0RG---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD1LF_0RA1RB_1RA1LF_0LG---_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.
