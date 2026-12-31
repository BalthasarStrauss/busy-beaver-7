(* SBC7_11451.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11451) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA---_1RF0LE_1LD1LE_0RA0RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA---_1RF0LE_1LD1LE_0RA0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA---_1RF0LE_1LD1LE_0RA0RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA---_1RF0LE_1LD1LE_0RA0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA---_1RF0LE_1LD1LE_1LG0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11451_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LE_0RC1LC_0LF1RD_1LA1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11451_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LE_0RC1LC_0LF1RD_1LA1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11451_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RC_0RF0LE_1LD1RD_0LE0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11451_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RE_1RA1LE_0RB0LF_0LD1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11451_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RE_1RA1LE_0RB0LF_0LD1LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11451_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_0LG1LC_1LD0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11451_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_0LG1LF_1LD0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LC_1LD0RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LC_1LD0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11451_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LC_1LD0RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
