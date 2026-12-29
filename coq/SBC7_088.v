(* SBC7_088.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 88) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_088_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE1LG_0LF0RA_1LD1LD_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_088_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE1RF_1RF0LD_0LG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_088_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RF1LD_0LE0RG_1LB1LA_1RB1RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LF1RD_0RE0LG_1RB1RA_1LB1LD_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_088_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1LA_1RE0LF_0LB1RD_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE1RA_1LE0RF_0RB1LD_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_088_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1LA_1RE0LF_0LB1RD_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0LG0RD_1RE1RA_1LE0RF_0RB1LD_0LD1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_088_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1RF_1RF0LD_0RC0RA_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_088_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_1LE1RG_1RF0LD_1RB0RA_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_088_07 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC1LG_1RF1RA_1LG0RA_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_088_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1RE0LF_0LD1LE_1RG1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_088_09 : ~halts (TM_from_str "1RB---_1LC0RD_---1RB_0RE0LA_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_088_10 : ~halts (TM_from_str "1RB---_1LC0RD_0LD1RC_0RE0RD_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_088_11 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RB_0LE0RC_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RE0LB_0RE0LC_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_088_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RB_0LE1LE_0RF1LE_1RG0LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_088_13 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RB_0LE1RC_0RF1LE_1RG0LB_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_088_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LF1LA_0LF1LE_0RB0LC_1RE1LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RF1RA_0RF1RE_0LB0RC_1LE1RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
