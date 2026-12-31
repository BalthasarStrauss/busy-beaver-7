(* SBC7_11948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11948_00 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD1RA_1LE1LF_0RB---_1LG0RE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11948_01 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD1RE_1LC1RD_0RG0LB_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11948_02 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD---_1RE0RC_0RA1LA_0RG1LG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11948_03 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD---_1RE1LG_0RA1LA_0RG1LG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11948_04 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD---_1RE1LG_0RA1LA_0RG1RG_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11948_05 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD0LG_0LE0LD_1RG0LF_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD0RG_0RE0RD_1LG0RF_1LC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_11948_06 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD0RA_0LE1LG_1RB1LF_0LC0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD0LA_0RE1RG_1LB1RF_0RC0LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11948_07 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD0RD_0LE1RB_1RB1LC_0LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD0LD_0RE1LB_1LB1RC_0RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11948_08 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE---_1RB0LB_0RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11948_09 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE---_1RB0LB_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11948_10 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE---_1RF0LB_0RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11948_11 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE---_1RF0LB_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11948_12 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE0LE_1RB0LB_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11948_13 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE0RB_1RB1RC_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11948_14 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE0RE_1RB0LB_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
