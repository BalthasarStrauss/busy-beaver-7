(* SBC7_12490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12490_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC1LG_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12490_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_1LE---_0LD0LF_1RA1LF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12490_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_1LE---_0LD0LF_1RA1LF_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12490_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_1LE---_0LD0LF_1RA1LF_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12490_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_1LE---_0LD0LF_1RA1LF_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12490_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_1LE---_0LD0LF_1RA1LF_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_12490_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0RB_1LE1LC_1LF0LE_0LA0RC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12490_07 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1LF_1LE0RB_1LC0LD_0RE0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12490_08 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1LF_1LE0RB_1LC0LD_0RE0RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11111 *)
Lemma sbc7_12490_09 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RF_1RE0LF_0LF0LD_1RA0LA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12490_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RG_0RE---_0LF0LF_0LA1LF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12490_11 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RG_1RE0LF_1LD---_0LA1LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12490_12 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD---_1LF0LE_0LE1LD_1RA1RF_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12490_13 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD---_1LF0LE_0LE1LD_1RA1RF_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12490_14 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD---_1LF0LE_0LE1LD_1RA1RF_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
