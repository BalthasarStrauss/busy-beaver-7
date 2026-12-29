(* SBC7_200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_200_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_0LE0LC_1RF1RA_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_200_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_0LE0LF_1RF1RA_0RG1LB_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RC_0RE0RF_1LF1LA_0LG1RB_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_200_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_1LA0LC_0RF1RF_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_200_03 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_1RE0LG_1LC1RF_0RD0RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_200_04 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LD_1LE1LA_1RF0LB_1LG0RF_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RD_1RE1RA_1LF0RB_1RG0LF_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_200_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0RD_1RE0LF_0RF0RG_1LC1RF_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_200_06 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0RD_1RE0LF_0RF0RG_1LC1RF_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_200_07 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RB0LB_0RG1RF_1LC0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_1LB0RB_0LG1LF_1RC0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_200_08 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RB0LB_0RG1RF_1LC0RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_1LB0RB_0LG1LF_1RC0LA_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_200_09 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1RB0LB_0RG1RF_1LC0RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_1LB0RB_0LG1LF_1RC0LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_200_10 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LD_1RB0LF_1RD0RG_0LG1LC_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_200_11 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RC0LE_1RF0LC_0RG1RA_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_200_12 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RD0LE_0RF0LC_1LG1RA_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_200_13 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RD0LE_1RF0LC_0RG1RA_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_200_14 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1RC_0RD0LE_1RF0LC_1RG1RA_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
