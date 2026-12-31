(* SBC7_11369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11369_00 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RE0RA_0RC1LD_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RE_0LE0LA_0LC1RD_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11369_01 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LB---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_11369_02 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LB---_0RC1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11369_03 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_0LE---_0RC1RF_1RG0RF_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11369_04 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1LB---_0RC1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11369_05 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1LE---_0RC1RF_1LB0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_11369_06 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RA0LB_1LE---_0RC1RF_1LF0RG_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=100110 d1a=11 *)
Lemma sbc7_11369_07 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LD1LB_1RE1RE_0RA0LC_0LG0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_0RD1RB_1LE1LE_0LA0RC_0RG0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11369_08 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LG1RD_0RF0RE_1LF---_0LB0RA_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11369_09 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LG1RD_0RF0RE_1LF---_0LB0RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_11369_10 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA0LD_0LE0RE_1RC0LA_1RE0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11369_11 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RG0LD_1LE0RC_1RF0LA_---0RA_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11369_12 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LF1RA_1RE0LE_0RC1RF_0LD0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11369_13 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1LE0RA_1LB1RE_1LB0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1RE0LA_1RB1LE_1RB0RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11369_14 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG0RA_1LE0RA_1LB1RE_1LB0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG0LA_1RE0LA_1RB1LE_1RB0RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
