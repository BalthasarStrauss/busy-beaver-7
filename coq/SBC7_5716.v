(* SBC7_5716.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5716) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5716_00 : ~halts (TM_from_str "1RB0RE_0LB0LC_0LD1LC_1RE1RA_1RF0RF_1RG1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5716_01 : ~halts (TM_from_str "1RB0RE_0LB0LC_0LD1LC_1RE1RA_1RF0RF_1RG1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5716_02 : ~halts (TM_from_str "1RB0RE_0LB0LC_0LD1LC_1RE1RA_1RF0RF_1RG1RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5716_03 : ~halts (TM_from_str "1RB0RE_0LB0LC_0RD1RE_1LA0RE_0RF0LG_1LD1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5716_04 : ~halts (TM_from_str "1RB0RE_0LB0LC_1LD---_1LE1LF_1RF0LA_1LD0RG_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1RD---_1RE1RF_1LF0RA_1RD0LG_1LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5716_05 : ~halts (TM_from_str "1RB0RE_0LB0LC_1LD---_1LE1LF_1RF0LA_1LD0RG_1RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1RD---_1RE1RF_1LF0RA_1RD0LG_1LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5716_06 : ~halts (TM_from_str "1RB0RE_0LB0LC_1LD0RF_1LE1LC_1RC0LA_0RG1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1RD0LF_1RE1RC_1LC0RA_0LG1LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5716_07 : ~halts (TM_from_str "1RB0RE_0LB0LC_1LD0RF_1LE1LC_1RC0LA_1RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1RD0LF_1RE1RC_1LC0RA_1LG1LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_5716_08 : ~halts (TM_from_str "1RB0RE_0LB0RC_0RD---_1LE1LG_1LF1RB_1LG0LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_0LD---_1RE1RG_1RF1LB_1RG0RF_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5716_09 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0RD_1LA1RE_0RC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0LD_1RA1LE_0LC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5716_10 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD0LF_0LA0RA_1LF---_0LG0RC_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD0RF_0RA0LA_1RF---_0RG0LC_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5716_11 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD0LF_0LA0RA_1LF---_0LG0RD_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD0RF_0RA0LA_1RF---_0RG0LD_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5716_12 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD0LF_0LA0RA_1LF---_0LG1RB_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD0RF_0RA0LA_1RF---_0RG1LB_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5716_13 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD0LF_1LA0RF_1LC0LE_1LE0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD0RF_1RA0LF_1RC0RE_1RE0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_5716_14 : ~halts (TM_from_str "1RB0RE_0LB0RC_1RD0LF_1RE0RA_1LF---_0LG0RC_1LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0LC_1LD0RF_1LE0LA_1RF---_0RG0LC_1RC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
