(* SBC7_768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_768_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_0LE1LA_0RF0LC_1LE1RC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_0RE1RA_0LF0RC_1RE1LC_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_768_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_0LE1LA_0RF0LC_1RC0LE_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_0RE1RA_0LF0RC_1LC0RE_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_768_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_0LE1LA_0RF0LC_1RC1RC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_0RE1RA_0LF0RC_1LC1LC_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_0RD1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_0LD1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_04 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_0RD1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_0LD1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_05 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_0RE1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_0LE1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_0RE1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_0LE1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_07 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_1RD1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_1LD1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_08 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_1RD1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_1LD1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_09 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_1RE1LF_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_1LE1RF_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_768_10 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_1LE1LF_1RE1RC_0LC1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_1RE1RF_1LE1LC_0RC1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_768_11 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1RD_1LC1LE_1RF0LE_0LD0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_768_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0LD_1LE0RE_1LF1LE_0LB0LD_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA0RD_1RE0LE_1RF1RE_0RB0RD_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_768_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0LD_1LE1LC_0LF0LE_0RC0LD_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA0RD_1RE1RC_0RF0RE_0LC0RD_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_768_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0RD_1LB1LE_0LF1LA_1LD0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RA0LD_1RB1RE_0RF1RA_1RD0RF_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.
