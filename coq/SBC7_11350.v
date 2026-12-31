(* SBC7_11350.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11350) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_11350_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LE0LD_1RA1LF_1RF1RF_0LA0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11350_01 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LE0RD_0RG1LA_0LF0RA_1LG---_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_11350_02 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LG0LD_1RA0LF_1RD1RD_1RC1LC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11350_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0LD_1LB0LE_1LG0RF_0RA0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11350_04 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0LD_1RE0LE_0RF0LC_0LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11350_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0LD_1RE0LE_0RF0LE_0LA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_11350_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA1LD_0RD0LE_1LF0RG_1LC---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11350_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RC0LD_1LC1LE_1RF0LB_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11350_08 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD1LD_0LB0RA_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD1RD_0RB0LA_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_11350_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RD1LD_0LB0RA_1RG0LF_1RB---_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LE_1LD1RD_0RB0LA_1LG0RF_1LB---_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11350_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF1LD_0LE0RC_1LC0LG_1RA0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11350_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF1LD_0LE0RC_1LC0RG_0RA0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11350_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RF1LD_0LE0RC_1LC0RG_1RA0RF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_11350_13 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RG0LD_0LE1RG_0RF0LB_1RD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001001 *)
Lemma sbc7_11350_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_---0LD_0LE0RG_1LA1RB_0RA1LG_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [0] [1] [1;0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1] 15000%N. Qed.
