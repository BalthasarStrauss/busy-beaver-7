(* SBC7_6137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6137_00 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1LC_1RE1RA_1RD---_0RG0RD_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_6137_01 : ~halts (TM_from_str "1RB0RF_0LC0RG_0LD1RD_1LE1RB_1RA0LB_1RG---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011101 d1=011001 d1a=1 *)
Lemma sbc7_6137_02 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RA1RD_1LE0LB_0LF0LD_1RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011101 d1=011001 d1a=1 *)
Lemma sbc7_6137_03 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RA1RD_1LE0LB_1LF0LD_1RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6137_04 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RE1RD_1LE---_1LA0RF_0RG0LD_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6137_05 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RE1RD_1RC0RB_0LF1RA_1LG---_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6137_06 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1LC_1RE0LA_1RB0RA_1RE1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LG_1RD1RC_1LE0RA_1LB0LA_1LE1RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6137_07 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1LC_1RE0LC_0LE0RA_1LB---_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_6137_08 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_0LE0LB_1RE0LA_1RG---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_6137_09 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_0RC0LE_1RF0LB_1RA---_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_6137_10 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_1LE0LB_1RA---_1RD1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_6137_11 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_1LE0LB_1RA---_1RD1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000001 d1=010101 d1a=0101 *)
Lemma sbc7_6137_12 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LD1RC_1LE0LB_1RA---_1RD1RG_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6137_13 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE0RD_1LB---_0RF0LC_0RB1LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6137_14 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE0RD_1LB---_0RF0LC_0RB1LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
