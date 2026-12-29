(* SBC7_6909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6909_00 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD---_1LF1RE_0RA0LF_1RG1LF_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6909_01 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0LE_1RA0RB_0LF0RD_0RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6909_02 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0LE_1RA0RB_0LF0RD_1RB0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6909_03 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0LE_1RA0RB_0LF0RD_1RB0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6909_04 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0LE_1RA0RB_0LF0RD_1RG0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6909_05 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6909_06 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1RF0LE_1LD0RF_0LD0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_6909_07 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1LB_0RF1LC_0LB0LG_---0RA_1RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1RB_0LF1RC_0RB0RG_---0LA_1LD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_6909_08 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1LB_0RF1LC_0LB0LG_---0RA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1RB_0LF1RC_0RB0RG_---0LA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6909_09 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1LF_1LA0LD_---0LA_0LE1RA_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1RF_1RA0RD_---0RA_0RE1LA_1LB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6909_10 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1RC_1RA0LE_0LC1RF_0RD0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6909_11 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD---_1LE1RG_1RF0LE_0LB0RC_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6909_12 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0LE_1LC0RF_1LC0LE_1RA0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6909_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0LE_1LC0RF_1LC0LE_1RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6909_14 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0LE_1LC0RF_1LC0LE_1RA1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
