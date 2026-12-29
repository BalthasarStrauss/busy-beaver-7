(* SBC7_3760.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3760) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3760_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LB_---0LE_1LA0LF_0RB1RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3760_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LB_1RC0RA_1LF1RF_1LA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3760_02 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LF_0LA0LA_0RC0LD_1RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3760_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LF_0LA0LA_1RC0LD_1RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3760_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LF_0LA0RA_0RC0LD_1RA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3760_05 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LG_0RE1LE_1LF0LD_1LA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1RG_0LE1RE_1RF0RD_1RA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_3760_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RA_0LF0LA_0RD1LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3760_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RD_0RB0LE_0LF1RE_1RA1LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3760_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RF_1LB1LE_0RF1LE_0RA0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3760_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RF_1LB1RE_0RF1LE_0RA0LC_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3760_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RF_1LB1RE_0RF1LE_0RA0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_3760_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RG_1LA1RD_---1LF_0LD0RB_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3760_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LC_0LA1RD_1LF0RE_1LG---_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD0RC_0RA1LD_1RF0LE_1RG---_1RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_3760_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LD_0LA1RF_1RG1LF_0RB0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_3760_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD0LD_0LA1RF_1RG1LF_0RB0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.
