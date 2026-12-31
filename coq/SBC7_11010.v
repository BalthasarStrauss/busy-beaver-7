(* SBC7_11010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11010_00 : ~halts (TM_from_str "1RB1RC_0RC0RD_1RD1LF_1RE0LG_1LA1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11010_01 : ~halts (TM_from_str "1RB1RC_0RC0RD_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11010_02 : ~halts (TM_from_str "1RB1RC_0RC0RE_0LD---_1RE0LE_0RF1LG_1LC1RD_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11010_03 : ~halts (TM_from_str "1RB1RC_0RC0RE_0LD1LD_1LA0LD_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_04 : ~halts (TM_from_str "1RB1RC_0RC0RE_0LD1LD_1LA0LD_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_11010_05 : ~halts (TM_from_str "1RB1RC_0RC0RE_0LD1RF_1LE1LA_0RA0LF_1LG---_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LE_0RD1LF_1RE1RA_0LA0RF_1RG---_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_06 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LF_1LE0RF_1LA1LF_0RA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_07 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LF_1LE0RG_1LA1RC_---1LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_08 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LF_1LE0RG_1LA1RC_---1LE_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_09 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LF_1LE0RG_1LA1RC_---1LE_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_10 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LF_1RE0RG_1LA1LG_---1LE_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_11 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LG_1LE0RF_1LA1LF_0RA0LC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_12 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LG_1LE0RF_1LA1LF_0RA1LE_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_13 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LG_1LE0RF_1LA1LF_0RA1RD_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11010_14 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD0LG_1LE0RF_1LA1LF_0RA1RE_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
