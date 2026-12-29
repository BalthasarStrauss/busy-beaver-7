(* SBC7_6061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6061_00 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RC_1RF0RA_1LB---_1LB1RD_1LF1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6061_01 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1RE_0LA1LD_0RB0RF_---0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6061_02 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1RG_1LA0RE_0RC0LF_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_6061_03 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1LA_1LE0RF_1LB1LC_---0RB_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1RA_1RE0LF_1RB1RC_---0LB_1RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_6061_04 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1LA_1LE0RF_1LB1LC_---0RB_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1RA_1RE0LF_1RB1RC_---0LB_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_05 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_06 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_07 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_09 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1RC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1LC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1RC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1LC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_11 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1RC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1LC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_12 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1RC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1LC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_6061_13 : ~halts (TM_from_str "1RB0RE_1RC0RA_0LD1LA_1LE1LD_0RC0LF_1RC1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0RD1RA_1RE1RD_0LC0RF_1LC1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6061_14 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0LG_1LE---_1RF1RB_1RE0LC_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
