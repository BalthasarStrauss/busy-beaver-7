(* SBC7_1693.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1693) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1693_00 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0RE_0LA1LD_0LC1LA_1RG0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_1693_01 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1LA_0RA0LE_1LA1LE_0LD1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD1RA_0LA0RE_1RA1RE_0RD1LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1693_02 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1LE_0LA1LD_0LG0RB_1RB1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD1RE_0RA1RD_0RG0LB_1LB1RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1693_03 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD1RB_---1LE_0LA1LE_1RG0RC_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_1693_04 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD---_0RE0LF_1LF1LA_1LG0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0LD---_0LE0RF_1RF1RA_1RG0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1693_05 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD0LG_1LE1RB_0LB1RA_0LD---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1693_06 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD1LB_1LE1RB_0LB1RA_0LD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1693_07 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD1LG_1LE1RB_0LB1RA_0LD---_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1693_08 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD1LG_1LE1RB_0LB1RA_0LD---_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1693_09 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD1LG_1LE1RB_0LB1RA_0LD0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1693_10 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD1LG_1LE1RB_0LB1RA_0LD0RC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1693_11 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LC1LD_0LF0LE_1LA0RG_1LE1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RC1RD_0RF0RE_1RA0LG_1RE1LB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1693_12 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD0LF_1RF0LE_1RG0LC_0RG1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_1693_13 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1LG_1LA0LE_0LD1LF_0RG---_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1RG_1RA0RE_0RD1RF_0LG---_1LC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1693_14 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RA_1RE0LG_0LF---_0LA0LG_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
