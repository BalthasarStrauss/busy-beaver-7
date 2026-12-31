(* SBC7_10590.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10590) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10590_00 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD0RA_1LE1RE_0LF0LF_1RB1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10590_01 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LE_1RA1LE_0LF1LC_1LC---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10590_02 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LE_1RA1LE_1LF1LC_1RC---_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10590_03 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LE_1RF0LC_1LD1RD_0RC0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10590_04 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LE_1RF0LE_0LF1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_10590_05 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LE_1RF1RE_0LF1LC_1RA1RF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10590_06 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LF_1RA0LE_0RA0LE_1LB1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10590_07 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LF_1RE0RD_0LC1LA_1LB1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10590_08 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0LF_1RE0RD_0LC1RA_1LB1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10590_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RA_0LB0LE_1LF0LC_1LB---_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=11111 *)
Lemma sbc7_10590_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RD_0RF1LE_1LF0LB_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=11111 *)
Lemma sbc7_10590_11 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD0RG_0RF1LE_1LF0LB_1RA0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_10590_12 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1LA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1RA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_10590_13 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RA_---0LE_1RB0LF_1LE1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1LA_---0RE_1LB0RF_1RE1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10590_14 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RD_0RB0LE_0LE1LF_0LA0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
