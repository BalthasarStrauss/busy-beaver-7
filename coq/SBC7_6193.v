(* SBC7_6193.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6193) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6193_00 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LB_1LE1RG_1RA0LC_---1RA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_6193_01 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC0LA_1LF0LG_1RA0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_6193_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC0LA_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_6193_03 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC0LA_1LF1LG_1RA0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_6193_04 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC0RA_1LF0LG_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_6193_05 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC0RA_1LF1LG_1RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_6193_06 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_0RC1LG_1LF0RA_1RA0LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6193_07 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_1LE0RG_1LA1RF_---0LC_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD0RE_1RE0LG_1RA1LF_---0RC_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6193_08 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD0LE_1LE0RG_1LA1RF_---0LC_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD0RE_1RE0LG_1RA1LF_---0RC_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6193_09 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1LD_1LE1RG_1RA0LC_---0RA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6193_10 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1LD_1LE1RG_1RA0LC_---1RA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6193_11 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD1LG_1LE1RE_1RA0LC_---0RA_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6193_12 : ~halts (TM_from_str "1RB0RF_0RC0RD_1RD0LF_0LE0RG_1LC1RE_0RD1RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6193_13 : ~halts (TM_from_str "1RB0RF_0RC0RD_1RD0RG_1LE0RF_1LA0LE_0LA0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6193_14 : ~halts (TM_from_str "1RB0RF_0RC0RD_1RD1RG_1LE---_0LA1LE_0LD0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
