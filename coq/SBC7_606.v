(* SBC7_606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_606_00 : ~halts (TM_from_str "1RB---_1LC0LF_0RF0RD_0RE1RD_1LF1LB_1LG0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LF0LD_0LE1LD_1RF1RB_1RG0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_606_01 : ~halts (TM_from_str "1RB---_1LC0LF_0RG0LD_1RE1LA_1LB0RC_0LB0RC_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LG0RD_1LE1RA_1RB0LC_0RB0LC_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_606_02 : ~halts (TM_from_str "1RB---_1LC0LF_0RG0LD_1RE1LA_1LB0RC_0LB0RC_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LG0RD_1LE1RA_1RB0LC_0RB0LC_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_606_03 : ~halts (TM_from_str "1RB---_1LC0LF_0RG1LD_0LE1LA_0RF0LC_1LA1RC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LG1RD_0RE1RA_0LF0RC_1RA1LC_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_606_04 : ~halts (TM_from_str "1RB---_1LC0LF_0RG1LD_0LE1LA_0RF0LC_1LE1RC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LG1RD_0RE1RA_0LF0RC_1RE1LC_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_606_05 : ~halts (TM_from_str "1RB---_1LC0LF_0RG1LD_0LE1LA_0RF0LC_1RC1RC_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LG1RD_0RE1RA_0LF0RC_1LC1LC_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_606_06 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LB_0RE1RB_1RF1RE_0LD0RG_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_606_07 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LC_1RE0LB_1RG0RB_0RE0RC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RD0RC_1LE0RB_1LG0LB_0LE0LC_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_606_08 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0LD_1LB0RC_0RF0RF_0LC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0RD_1RB0LC_0LF0LF_0RC1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_606_09 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0LD_1LB0RC_0RF1RC_0LC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0RD_1RB0LC_0LF1LC_0RC1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_606_10 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0LD_1LB0RC_0RF1RC_0LC1RG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0RD_1RB0LC_0LF1LC_0RC1LG_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_606_11 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0LD_1LB1RC_0RF0RF_0LC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0RD_1RB1LC_0LF0LF_0RC1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_606_12 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0LD_1LB1RC_1RC0RF_0LC1RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0RD_1RB1LC_1LC0LF_0RC1LG_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_606_13 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_0LB1RC_0LA1LF_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_0RB1LC_0RA1RF_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_606_14 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_0LA0LA_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_0RA0RA_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
