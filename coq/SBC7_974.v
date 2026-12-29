(* SBC7_974.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 974) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_974_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1LG_1RF0LE_1LC0RD_0LG0RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1RG_1LF0RE_1RC0LD_0RG0LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_974_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RB_0LA0LE_0LG1LF_1LC0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_1RD1LB_0RA0RE_0RG1RF_1RC0RD_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_974_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RD_0RE0LD_1RF1RA_0LG0LD_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_974_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RD_0RE0LD_1RF1RA_0LG1LC_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF0LE_1LD1RC_0RB0LG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF1LE_0RE0LC_0RB1RG_0LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF1LE_0RG0LC_0RB0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_974_07 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0LF1RE_1RA1LF_0RB0LG_0LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_974_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_0RG0LE_0RF0LE_0LG1LB_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_1RC0LE_1LG0LF_0RB0RA_0LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LF0LE_1LD1RE_0RB1LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LF1LE_0RE0LC_0RB1LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_1LD1RF_0LF1RE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_1LD1RF_0RD0RA_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_974_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RG_0LG0LE_1LD1RF_1LE1LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
