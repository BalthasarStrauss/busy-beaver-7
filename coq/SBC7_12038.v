(* SBC7_12038.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12038) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12038_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LD_1LA1LD_1RA1RA_0RB0RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_12038_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LD_1LE1LG_1RA0LG_1RB---_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD0RD_1RE1RG_1LA0RG_1LB---_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_12038_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1LE1LC_1RA0LB_1RE0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RB_1RE1RC_1LA0RB_1LE0LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_12038_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1LE1LG_1RA0LB_1RE0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RB_1RE1RG_1LA0RB_1LE0LC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12038_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LB_1RA1LB_1LD0LB_0RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12038_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1RE0RF_0RF---_0LB1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12038_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1RE1LC_0RA0LB_0RB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12038_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1RE1LC_0RA0LB_0RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12038_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1RE1LC_0RA0LG_0RB1RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12038_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1RE1LC_0RA0LG_0RB1RE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12038_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1RE1LC_0RA0RG_0RB1RE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12038_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1RE1LC_0RF---_0LB1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12038_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LE0LD_1LA0LF_0LD1RG_0LD1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RE0RD_1RA0RF_0RD1LG_0RD1RB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12038_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LE0LD_1LA1LG_1RA0RC_0RB---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12038_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LE0LD_1RE1LC_1RA1LG_1RB---_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
