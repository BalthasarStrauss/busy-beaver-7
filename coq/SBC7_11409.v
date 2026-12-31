(* SBC7_11409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11409_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA---_0RE1LE_0LG0RF_0RA1LA_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11409_01 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA---_0RE1RE_0LF0RG_1RG1LE_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11409_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA---_1RF1LE_0LD1RB_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11409_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA---_1RF1LE_0LD1RB_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11409_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA---_1RF1LE_0LD1RB_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11409_05 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RD_0RF1LE_1RF1LA_0RG0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11409_06 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RD_0RF1LE_1RF1LA_1RG0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11409_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RE_0RB1LE_1RF0LC_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_11409_08 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RE_1LA1LE_1RF0LC_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11409_09 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RF_0RB1LE_1RG0LC_1RG---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11409_10 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RF_0RB1LE_1RG0LC_1RG---_1LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11409_11 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA0RG_1RF1LE_0LD1RB_0RA1LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11409_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0LF_0LC0LE_1RF1LF_0LB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0RF_0RC0RE_1LF1RF_0RB0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_11409_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0LG_0LC0LE_1RF1LF_0LB---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0RG_0RC0RE_1LF1RF_0RB---_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_11409_14 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_0LG1RF_1RF0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
