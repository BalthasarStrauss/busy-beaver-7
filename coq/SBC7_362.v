(* SBC7_362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_00 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LE_1LF0RA_0RB1LC_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_01 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LF_1LD0RA_0LG0RA_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_02 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1RE0LF_1LD0RA_0LG0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_362_03 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LB_1LE0RE_0LF1RC_1RC1LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_362_04 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LG_1LE1LA_0LF0RC_1RC1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0LD0RG_1RE1RA_0RF0LC_1LC1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_05 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0LG_1RE0LE_0LF0RA_1LD1RF_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_06 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LA_1RE0LE_0LF0RA_1LD1RF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_07 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LA_1RE0LE_0LF0RA_1LD1RG_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_362_08 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LA_1RE0LE_1LF0RA_0RB0LE_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_09 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LA_1RE0LE_1LF0RA_0RB1LC_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_10 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LA_1RE0LF_1LD0RA_0LG0RA_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_11 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LA_1RE0LF_1LD0RA_0LG0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_362_12 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1LG_1RE0LE_0LF0RA_1LD1RF_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_362_13 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1RA_0LE0LD_1LF1LB_1LG0RE_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0LD1LA_0RE0RD_1RF1RB_1RG0LE_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_362_14 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1RA_0LE0LD_1RD1LF_1LG0RC_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_0LD1LA_0RE0RD_1LD1RF_1RG0LC_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
