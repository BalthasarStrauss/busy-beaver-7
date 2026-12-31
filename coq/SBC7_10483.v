(* SBC7_10483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10483_00 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1LE_1LE---_1RE0LF_1LG1LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10483_01 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1LF_1LE---_1RE0LC_0LG1LG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10483_02 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1LF_1LE---_1RF0LC_0LG1LG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10483_03 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1RC_0LE---_0LF1LF_1LG0LF_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10483_04 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1RE_0LE---_0LF1LF_1LG0LF_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10483_05 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB0RD_0LE---_0LF1LF_1LG0LF_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10483_06 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB0RD_1LE---_1RE0LF_1LG1LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10483_07 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB1RD_0LE---_1LG1LF_1RF0LE_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10483_08 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB1RD_1RE---_0LF1LF_1LG0LF_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10483_09 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LB1RD_1RE1LF_0LF---_1LG0LF_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10483_10 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD---_1LE0LC_1RF0LF_1LD0RA_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10483_11 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD---_1LE0LF_1RF0LF_1LD0RA_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10483_12 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD---_1LE0RA_1LF0LD_1RD0LD_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10483_13 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD---_1LE1LG_1RF0LF_1LD0RA_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_10483_14 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LB_1LE---_1LF0LC_0RA1RB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
