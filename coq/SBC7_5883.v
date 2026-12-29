(* SBC7_5883.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5883) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_5883_00 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_5883_01 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_02 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD0RE_1RE0LE_0RF0LF_1LC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_03 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1LG_1RE0LE_0RF0LF_1LC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_04 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1LG_1RE0LE_0RF1RC_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_05 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1LG_1RE0LE_0RF1RC_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_06 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1RG_1RE0LE_0RF0LC_1LC1RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5883_07 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD1RG_1RE0LE_0RF0LE_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5883_08 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5883_09 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_10 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RD_0LA0RD_0LF---_1LG0LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LD_0RA0LD_0RF---_1RG0RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_11 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RD_0LA1LB_0LF---_1LG0LD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LD_0RA1RB_0RF---_1RG0RD_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_12 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RD_0LA1LB_0LF---_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LD_0RA1RB_0RF---_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5883_13 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RD_0LA1RB_0LF---_1LG0LD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LD_0RA1LB_0RF---_1RG0RD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5883_14 : ~halts (TM_from_str "1RB0RE_0RC1RE_1LD0RG_0LA1LA_0LF0LD_1LC---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LE_1RD0LG_0RA1RA_0RF0RD_1RC---_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.
