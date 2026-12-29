(* SBC7_5665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5665_00 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LC_1RD1RE_1RF0RA_---0LC_0LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_01 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0RA_0RB---_1RF0LF_0RB1LC_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0RA_0RB---_1RF0LF_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0RA_0RB---_1RF0LF_0RB1LC_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_04 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0RA_0RB1LC_0RF0LD_0LG---_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0RA_0RB1LC_1RF0LD_0LG---_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5665_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0RA_1LC---_1LF0LA_1RC0LE_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5665_07 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0RA_1LC---_1LF0LA_1RC1RE_0RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_5665_08 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE1RA_1LC0RE_1RG0LF_1LC0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5665_09 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LF0RA_1RE---_0RB1LC_0LG0RC_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5665_10 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LF1RD_---0LE_0RF0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LG_0RF1LD_---0RE_0LF0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_11 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0LE---_0RF---_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0LE---_1RD0RF_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_13 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0RE---_0LF1LF_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5665_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LG0RA_0RE---_0LF1RG_0RB1LC_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
