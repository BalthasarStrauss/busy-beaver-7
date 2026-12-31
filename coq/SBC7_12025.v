(* SBC7_12025.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12025) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12025_00 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0LD_1LE1LD_0LF0LF_0LB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0RD_1RE1RD_0RF0RF_0RB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12025_01 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12025_02 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12025_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12025_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0LD_1LE1LD_0LF0LG_0LB---_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0RD_1RE1RD_0RF0RG_0RB---_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12025_05 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0LD_1LE1LD_1LF0LG_0RE---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0RD_1RE1RD_1RF0RG_0LE---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=011101 d1a=- *)
Lemma sbc7_12025_06 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA0RD_---1LE_0LF0LB_0LB1RG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LA0LD_---1RE_0RF0RB_0RB1LG_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12025_07 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RA1LD_0RE1LD_---0LB_1RA0RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_12025_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LD_1LE0LG_1LF0RA_1RA1RF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110011 d1=111111 d1a=11111 *)
Lemma sbc7_12025_09 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LD_1LE0LG_1LF0RF_1RA1RF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12025_10 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB0LG_0LF0RA_0LB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB0RG_0RF0LA_0RB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12025_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB0LG_0LG0RA_0LB---_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB0RG_0RG0LA_0RB---_0LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12025_12 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB0RC_---0RA_1RG0LB_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB0LC_---0LA_1LG0RB_0RG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12025_13 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB0RC_0LF0RA_0LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB0LC_0RF0LA_0RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12025_14 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB0RC_0LF0RA_0LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB0LC_0RF0LA_0RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
