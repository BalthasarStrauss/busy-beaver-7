(* SBC7_12031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12031_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RF0LD_1RA0LE_1LD1RC_1RB1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12031_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RF0LD_1RA0LE_1LD1RC_1RB1LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_12031_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RF0LD_1RE1LG_1LA0RA_---1RB_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12031_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_0RC1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12031_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0RC_1LE0RC_1LA0RF_---0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0LC_1RE0LC_1RA0LF_---0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12031_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA1LA_1LB0RE_0RD1RA_0RG0LG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12031_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA1RB_1LE0RC_1LA0RF_---0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA1LB_1RE0LC_1RA0LF_---0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12031_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LC1LD_1RC1LE_1LF---_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RC1RD_1LC1RE_1RF---_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_12031_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD0RB_0RE0LF_1RC0RE_0LG1RC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12031_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD1LC_1RE0LB_0RF0RA_0LB1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RD1RC_1LE0RB_0LF0LA_0RB1RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12031_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD1LD_0RB1LE_1LF---_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_1RD1RD_0LB1RE_1RF---_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_12031_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA0LC_1RG0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_12031_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA0LC_1RG0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12031_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA0LG_0LD0RE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12031_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA0LG_0LD0RF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.
