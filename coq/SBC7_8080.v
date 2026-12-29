(* SBC7_8080.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8080) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8080_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC1RA_0RE0LD_1RF1LF_0LA1RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 1%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8080_01 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC1RD_0LE0RA_1LA1RF_0RG---_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8080_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE---_1LF0LC_1RC0RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8080_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE---_1LF0LC_1RC0RA_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8080_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE---_1LF0LC_1RF0RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_8080_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE---_1LF0RC_1RC0RA_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_8080_06 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0RG_0LE---_1LF1RE_1RC0RA_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8080_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1LG_0LE0RA_1LA1LF_0LG---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1RG_0RE0LA_1RA1RF_0RG---_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8080_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1LG_1LE1RE_0RF0LC_1LA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8080_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_0LA0LE_0RF0LB_1RF0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8080_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_0LA0LE_0RF0LB_1RF1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8080_11 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_0LA0LE_0RF1LD_1RF0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8080_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_0LA0LE_0RF1LD_1RF1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8080_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_0LA0LE_0RF1RD_1RF0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8080_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RA_0LA0LE_0RF1RD_1RF1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
