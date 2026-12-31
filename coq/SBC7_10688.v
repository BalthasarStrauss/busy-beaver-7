(* SBC7_10688.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10688) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10688_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0RD_---0RB_1RB0LG_1RA1RC_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10688_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0RD_---0RB_1RB0LG_1RA1RC_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10688_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0RD_---0RB_1RB0LG_1RA1RG_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10688_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE0RD_1LG0RB_1RB0LC_1RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10688_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10688_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC---_1LF0LA_0RA0RG_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC---_1RF0RA_0LA0LG_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10688_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LE1LD_0LC1RG_1LF0LA_0RA0RD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RE1RD_0RC1LG_1RF0RA_0LA0LD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_10688_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LF0LD_1LE0LE_0LB---_0RG0RC_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_10688_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_1LC0LE_1RF0LA_0RG---_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_10688_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_1LC0LE_1RF0LA_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_10688_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_1LC0LE_1RF0LA_0RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_10688_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RA0LD_1RD0LE_1LD1LB_1LD1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1LA0RD_1LD0RE_1RD1RB_1RD1LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_10688_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RB0LD_1RD0LE_1LD1LB_1LD1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1LB0RD_1LD0RE_1RD1RB_1RD1LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10688_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10688_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RD0LC_1LE0RG_1RA0RF_0RD0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
