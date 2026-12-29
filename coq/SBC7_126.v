(* SBC7_126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_126_00 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LA0LE_0LC1LD_0RB1RG_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_126_01 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1LE0LD_0LA0LF_0RE0LG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1RE0RD_0RA0RF_0LE0RG_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_126_02 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LA0LE_0LF0RE_1LD0LC_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_126_03 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LE_1LC0RF_1LD0LC_1LA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RE_1RC0LF_1RD0RC_1RA0LG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_126_04 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LF_1RE0LB_1LC0RG_0LA1LE_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_126_05 : ~halts (TM_from_str "1RB---_1RC1RC_0RD0RC_1RE0LF_1LD0RA_0LG0RB_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_126_06 : ~halts (TM_from_str "1RB---_1RC1RC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_126_07 : ~halts (TM_from_str "1RB---_1RC1RC_1LC0RD_0RE0RE_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_126_08 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RG_0LE0LE_0LF1LE_1RA1RC_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_126_09 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0RC_0RE0LF_1RF1RG_0LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_126_10 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE0RG_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_126_11 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE1RG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_126_12 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RA_1LE1RG_0LB0RF_0RD0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01001 *)
Lemma sbc7_126_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RD_1RG1LE_0RA0LF_0LC1RD_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_126_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RD_0RG0LE_0LG1LF_0LC1RD_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
