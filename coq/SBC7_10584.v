(* SBC7_10584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10584_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1RG_0LF0LE_1LC0LD_1LG---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1LG_0RF0RE_1RC0RD_1RG---_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10584_01 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1RG_1RC0LE_1LF0LD_1LC---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1LG_1LC0RE_1RF0RD_1RC---_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_10584_02 : ~halts (TM_from_str "1RB1RA_1RC0RC_0RD1RB_1LE1RF_0LF1LC_0LA0LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10584_03 : ~halts (TM_from_str "1RB1RA_1RC0RC_0RD1RC_0LE0RA_0LF---_1RD0LG_1LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10584_04 : ~halts (TM_from_str "1RB1RA_1RC0RC_0RD1RC_1LE0RA_0LF---_1RD0LG_1LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10584_05 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1RA_0RG0LE_---0LF_1LB1LG_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1LA_0LG0RE_---0RF_1RB1RG_0RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10584_06 : ~halts (TM_from_str "1RB1RA_1RC0RC_1RD1RB_1RE0LG_1RF1LE_0LG0LA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10584_07 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LB---_0RE0LB_1RF0LF_1LG0RA_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10584_08 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LB---_0RE0LB_1RF0LF_1LG0RA_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10584_09 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LB---_0RE0LB_1RF0LF_1LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10584_10 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LB---_0RE0RE_1RF0LF_1LG0RA_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=10 qR=11 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_10584_11 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LB---_0RE0RE_1RF0LF_1LG0RA_1LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B F [1;0] [1;1] [1;1;0] [1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10584_12 : ~halts (TM_from_str "1RB1RA_1RC0RD_0LD---_0RE0RE_1RF0LF_1LG0RA_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10584_13 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LB---_0LB0RE_1RF0LF_1LG0RA_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10584_14 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LB---_0RE0RE_1RF0LF_1LG0RA_1LE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
