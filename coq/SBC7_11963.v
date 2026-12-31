(* SBC7_11963.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11963) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11963_00 : ~halts (TM_from_str "1RB1RF_0RC0RG_0LD1LA_1LE1RD_1RC0LF_0LD0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11963_01 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD---_1LE0RA_1LF0LG_1RD0LE_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11963_02 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD---_1LE0RA_1LF1LE_1RD0LE_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11963_03 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD0LC_1LE---_1LF1LB_1RA0LE_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11963_04 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD0LC_1LE---_1LF1LB_1RA0LE_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11963_05 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD1LE_1LB---_1LF1LB_1RA0LE_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11963_06 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD1LE_1LB---_1LF1LB_1RA0LE_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11963_07 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD1LE_1LE---_1LF1LB_1RA0LE_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11963_08 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD1LE_1LE---_1LF1LB_1RA0LE_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_11963_09 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LB0LD_1LE0RA_1RA0LC_0LG---_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_11963_10 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LB0LD_1LE0RF_0LF0LC_1RA1RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_11963_11 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LB0LD_1LE1RA_1RA0LC_0LG---_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11963_12 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LB1RD_0LE---_1LA0LE_1LB1LE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11963_13 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD---_1LE0RA_1LF0LE_1RD0LB_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD---_1RE0LA_1RF0RE_1LD0RB_1LD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_11963_14 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD0LB_1LE0RB_1RA0LC_---0RG_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
