(* SBC7_11078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11078_00 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RD1RD_1LE0RA_1LF0LE_1LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_1LD1LD_1RE0LA_1RF0RE_1RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_11078_01 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RE0LB_0RE1LC_1RF0RE_1RA1RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;1;0;1;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11078_02 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RE0LB_1LC0RB_1RF0RE_1RA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11078_03 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RE0LB_1LC1LC_1RF0RE_1RA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11078_04 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RF1LD_0LE1RE_0LC0LB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11078_05 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RF1LD_0LE1RE_0LC0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11078_06 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RF1LD_0LE1RE_0LC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11078_07 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RF1LD_0LE1RE_1RD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11078_08 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RG0RB_---1RE_0LC0LF_0RA1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_11078_09 : ~halts (TM_from_str "1RB1RC_1LA1LE_---0LD_1RE1RD_1LF0RA_1LG0LF_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_---0RD_1LE1LD_1RF0LA_1RG0RF_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11078_10 : ~halts (TM_from_str "1RB1RC_1LA1LE_---1LD_1RA0LB_0RD1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11078_11 : ~halts (TM_from_str "1RB1RC_1LA1LE_---1LD_1RA0LB_0RD1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11078_12 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LD0LA_---0LB_1LC1RF_1RG1LF_0RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RD0RA_---0RB_1RC1LF_1LG1RF_0LE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11078_13 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RA0RD_1LA0RG_1RA0LF_1RB0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=111001 d1a=- *)
Lemma sbc7_11078_14 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RA0RD_1LA0RG_1RA0LF_1RB0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
