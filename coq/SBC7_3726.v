(* SBC7_3726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3726_00 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RF_0RB0LA_1LA0LG_1RB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LF_0LB0RA_1RA0RG_1LB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3726_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RF_1RB0LA_1LA0LG_1RB---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LF_1LB0RA_1RA0RG_1LB---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_3726_02 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD1RF_1RF0LA_0LD1RC_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_3726_03 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0LG_0LE0RD_1RA1LF_1LD1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0RG_0RE0LD_1LA1RF_1RD1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_3726_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RA_0LA0RG_1LF1RE_1LC0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3726_05 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RA_0LA0RG_1LF1RE_1RG0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3726_06 : ~halts (TM_from_str "1RB0LE_1RC1LE_0LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3726_07 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1LE1RF_0LB1LC_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3726_08 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1LE1RF_0LB1RF_0RG0LA_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3726_09 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1LE1RG_0LB0RF_0RC0LD_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3726_10 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1LE1RG_0LB0RF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3726_11 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1RE1RG_0LB0RF_0RC0LD_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3726_12 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1RE1RG_0LB0RF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3726_13 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0LB_1LE1RG_0LB0RF_0RC1LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3726_14 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0LC_1LE1RG_0LB0RF_0RC1LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
