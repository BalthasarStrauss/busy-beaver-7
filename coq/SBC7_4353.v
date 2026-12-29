(* SBC7_4353.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4353) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4353_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB0RB_1LF---_1RA0LG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB0LB_1RF---_1LA0RG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4353_01 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4353_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4353_03 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA1LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA1RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4353_04 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB0RB_1LF0LD_1LA1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB0LB_1RF0RD_1RA1RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4353_05 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF0LE_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4353_06 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF0LE_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4353_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF1LC_1LC1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4353_08 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4353_09 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF1RC_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4353_10 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF1RC_1LC1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4353_11 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF1RC_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_4353_12 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RG_1LE0RF_1LA0LD_---1RB_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD0LG_1RE0LF_1RA0RD_---1LB_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4353_13 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_0RF1LC_0LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_0LF1RC_0RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4353_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD1LA_0LE0RA_0RF1LC_0LA1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_1RD1RA_0RE0LA_0LF1RC_0RA1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
