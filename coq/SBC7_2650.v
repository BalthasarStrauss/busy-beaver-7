(* SBC7_2650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_2650_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1RF_1LE1LB_0LA1LE_1LF1RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD1LF_1RE1RB_0RA1RE_1RF1LD_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2650_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD---_1LE1RB_1LF0LE_1LG1LA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD---_1RE1LB_1RF0RE_1RG1RA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_2650_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD---_1LE1RF_1LG1LF_0RA0LD_0LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2650_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RA_1LE0RC_1LA1LF_1LA1RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2650_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RE_1LE1RB_0LB1LF_0RA1LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_2650_05 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RE_1LE1RB_0LB1LF_0RA1RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_2650_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0RF_1LE---_1LF0RA_1RG0LC_0LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_2650_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1LA_1LE1LC_0LB1LF_1LD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD1RA_1RE1RC_0RB1RF_1RD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_2650_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1LA_1LE1LC_0RD1LF_1LD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD1RA_1RE1RC_0LD1RF_1RD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_2650_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1LA_1LE1LC_1LA1LF_1LD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD1RA_1RE1RC_1RA1RF_1RD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_2650_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1LA_1LE1LC_1LB1LF_1LD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD1RA_1RE1RC_1RB1RF_1RD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_2650_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1LA_1LE1LC_1RD1LF_1LD---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD1RA_1RE1RC_1LD1RF_1RD---_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_2650_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD1RE_1LE1RA_1RC0LF_1LC0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2650_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_0LC1RD_0RE0RB_1LF1RG_0LA---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2650_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_0LC1RD_0RE0RB_1LF1RG_0LA---_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
