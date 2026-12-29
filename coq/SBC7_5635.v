(* SBC7_5635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5635_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RD0LC_1LE0RA_---0RF_1RG0LB_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5635_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE1LD_0LB1LG_---0RA_1RG0LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE1RD_0RB1RG_---0LA_1LG0RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=8 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_5635_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RF1LD_1LE0LB_0RD1RE_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 8%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;1;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5635_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LA0RA_0RB1LE_0LF---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5635_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_0RE1RB_1LF0RG_1RB---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5635_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1RE0LA_0RF0RB_0RG---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1LE0RA_0LF0LB_0LG---_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5635_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1RE0LA_1RF0RB_1LE---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1LE0RA_1LF0LB_1RE---_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5635_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1RE0LA_1RF0RB_1LE---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1LE0RA_1LF0LB_1RE---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5635_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RD1RE_0RF0RA_---0LB_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5635_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RD1RE_0RF0RA_---0LB_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5635_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RD1RE_0RF0RA_---0LB_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5635_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RD1RE_0RF0RA_---0LB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5635_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RD1RE_1RF0RA_---0LC_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5635_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RD1RE_1RF0RA_---0LC_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5635_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RD1RE_1RF0RA_---0LC_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
