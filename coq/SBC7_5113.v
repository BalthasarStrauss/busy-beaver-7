(* SBC7_5113.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5113) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5113_00 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD---_1RE1LF_1LF0RA_1RF0LG_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5113_01 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD0RB_1RE0LE_0RF1LC_1LC1RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5113_02 : ~halts (TM_from_str "1RB0RC_0LA0RG_0LD0RE_1RE1LC_0RF1LA_1LC1RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5113_03 : ~halts (TM_from_str "1RB0RC_0LA0RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5113_04 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE0RA_1LF0RB_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5113_05 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE0RA_1LF0RC_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5113_06 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE0RA_1LF1RB_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5113_07 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE0RA_1LF1RE_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5113_08 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE1LF_1RC0LB_1RG1LF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5113_09 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD---_0LE1RF_1RC0LB_1RG1LF_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5113_10 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD1RA_0LE0LE_1RF1LC_1RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5113_11 : ~halts (TM_from_str "1RB0RC_0LA0RG_1LD1RA_0LE0RF_1RF1LC_1RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5113_12 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0LB_1LE0RG_1LC0LF_0LE---_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LG_1LD0RB_1RE0LG_1RC0RF_0RE---_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5113_13 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_5113_14 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0LD_1LE1RA_0LD0LF_1LA1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
