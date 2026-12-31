(* SBC7_10554.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10554) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10554_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE1LC_1RC1LE_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_10554_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RF0LD_1LE1LC_1RC1LE_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10554_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD0LD_0LE1LF_0RF---_1LG0LB_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD0RD_0RE1RF_0LF---_1RG0RB_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10554_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD1LD_1RA1LE_0LB0LF_1LF0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD1RD_1LA1RE_0RB0RF_1RF0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10554_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD1LD_1RA1LE_0LB0LF_1LF0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RD1RD_1LA1RE_0RB0RF_1RF0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10554_05 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD1RC_1RF0LE_1LD1LE_---0RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10554_06 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LE0LD_0LB0RD_1RE1RF_1RB---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10554_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LE0LD_0LB1LC_1RE1RF_1RB---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10554_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LF0LD_0LE0RD_1LC0RA_1LG---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10554_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LF0LD_0LE1LC_1LC0RA_1LG---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_10554_10 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LF0LD_1LE0RA_1LF---_0RG1RB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10554_11 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LG1LD_1RA1LE_0LB0LF_1LF0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_0RG1RD_1LA1RE_0RB0RF_1RF0RD_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_10554_12 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA0LD_1LE0LF_0RE0LB_1RC---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_10554_13 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA0LD_1LE0LF_0RE0LB_1RC---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_10554_14 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA0LD_1LE0LF_0RE0LB_1RG---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
