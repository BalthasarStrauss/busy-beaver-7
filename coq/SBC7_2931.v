(* SBC7_2931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_2931_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LE_1LG1LE_1LC0LB_1RB1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RE_1RG1RE_1RC0RB_1LB1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2931_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LF_1LB0LE_1LD1LG_1LF1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RF_1RB0RE_1RD1RG_1RF1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_2931_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LF_1LB0LE_1LD1LG_1RB1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RF_1RB0RE_1RD1RG_1LB1LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2931_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LF_1RB1LE_0RE0LC_1RC1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_2931_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1LC0RE_1RB1LA_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_1RC0LE_1LB1RA_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_2931_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1LC0RE_1RB1LE_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_1RC0LE_1LB1RE_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2931_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1LE1LE_1LC---_1RB1RG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_1RE1RE_1RC---_1LB1LG_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2931_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1LE1LE_1LC---_1RB1RG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_1RE1RE_1RC---_1LB1LG_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_2931_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1LG1LE_1LC---_1RB1RG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_1RG1RE_1RC---_1LB1LG_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2931_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_1RB1LE_0RE0LC_1RC0RD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2931_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_0LG1LE_0RB0LD_0LE---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2931_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_0LG1LE_0RB0LD_0LE---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2931_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_0LG1LE_0RB0LD_1RC---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2931_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RC_0RF0LC_0RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2931_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1LE1RC_0RF0LG_0RB0LC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
