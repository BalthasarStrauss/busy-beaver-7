(* SBC7_3745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=101 d1=100 d1a=- *)
Lemma sbc7_3745_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RG_1RA1LE_---0LF_0LC1LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LG_1LA1RE_---0RF_0RC1RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_3745_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1LA_0RB0RC_1RF0LC_1RF0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_3745_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1LA_0RB0RC_1RF0LC_1RF0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_3745_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1LA_0RB0RC_1RF0LC_1RF1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_3745_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1LA_0RB0RC_1RF0LC_1RF1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_3745_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB1LA_0RF0LC_1RF0LC_1RG---_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_3745_06 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LC0RB_1LE0RA_0LB0LF_0LA0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3745_07 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RB_0LF1LA_1LD1LE_1LG0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LB_0RF1RA_1RD1RE_1RG0LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3745_08 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RB_0LF1LA_1LD1LE_1LG0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LB_0RF1RA_1RD1RE_1RG0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3745_09 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RB_0LF1LA_1LD1LE_1LG0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LB_0RF1RA_1RD1RE_1RG0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3745_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RB_0LF1LA_1LD1LE_1LG1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LB_0RF1RA_1RD1RE_1RG1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_3745_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RB_0LF1LA_1LD1LE_1RD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LB_0RF1RA_1RD1RE_1LD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3745_12 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RD_0RF0LE_1LG1LC_0RA0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3745_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RD_0RF0LE_1LG1LF_0RA0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3745_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC0LD_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
