(* SBC7_11940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11940_00 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RD_1LE0RB_1LG0LF_0LD0RA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11940_01 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1RD_1LE0RB_1RG0LF_0LD0RA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_11940_02 : ~halts (TM_from_str "1RB1RF_0RC0LA_0LD0RD_1RE0LF_0RF---_1LG1RA_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11940_03 : ~halts (TM_from_str "1RB1RF_0RC0LA_0RD0RB_1RE1RA_0LA1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_11940_04 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD0RA_0LE1LG_1RB1LF_0LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD0LA_0RE1RG_1LB1RF_0RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110110 d1=100110 d1a=1 *)
Lemma sbc7_11940_05 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD0RA_1LE---_0LG0RF_0RE0LC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD0LA_1RE---_0RG0LF_0LE0RC_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11940_06 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD0RD_0LE1RB_1RB1LC_0LF0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RF0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11940_07 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1LA_0LE0RG_1RB1LC_0LD---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1RA_0RE0LG_1LB1RC_0RD---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_11940_08 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LE_1LC0RG_1LA0LD_1RG0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11940_09 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LE_1RE1RA_1LC1LF_0RC1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_11940_10 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LG_1LE---_0LA0RA_1LC1RA_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11940_11 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11940_12 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_11940_13 : ~halts (TM_from_str "1RB1RF_0RC0LA_1RD1RE_1LE0LG_0RA0LD_1RB---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11940_14 : ~halts (TM_from_str "1RB1RF_0RC0LB_0LD0LG_1LE---_1RG1LF_1LB0RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_0RD0RG_1RE---_1LG1RF_1RB0LA_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
