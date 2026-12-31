(* SBC7_10474.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10474) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10474_00 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0RF_0LA0LF_1LF1RB_1LG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0LF_0RA0RF_1RF1LB_1RG1RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10474_01 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD1RG_0LE1LE_1RA0RF_0LA0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10474_02 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LB_1LB---_0RA0LF_0LG1LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10474_03 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LB_1LB---_1LG0LF_1LE0RA_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_10474_04 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LD_1LC1LB_1RF0LE_0RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_10474_05 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LD_1LC1LB_1RF0LE_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_10474_06 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LD_1LC1LB_1RF0LE_0RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10474_07 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LG_1LB---_0RA0LF_0LG1LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10474_08 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LG_1LB---_0RA0LF_0LG1LG_1LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10474_09 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LG_1LB---_0RA0LF_1LB1LG_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10474_10 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0LG_1LB---_0RA0LF_1LB1LG_1LE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10474_11 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LF_1LE---_0RA1RF_1LG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10474_12 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LG_1LE---_1RA1RF_0RF0LC_0LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10474_13 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LG_1LE---_1RA1RF_1RF0LC_0LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10474_14 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD1LG_1LE---_1RA1RF_1RG0LC_0LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
