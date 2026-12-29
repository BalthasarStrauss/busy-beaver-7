(* SBC7_4677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_4677_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_4677_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RA_1LB1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_4677_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RA_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4677_03 : ~halts (TM_from_str "1RB0RA_1LC0LE_---0LD_1RA1LG_0RC1RF_0RD0RG_1LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4677_04 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD0LD_1RA0LF_---0RF_0RG1LB_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4677_05 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD0LD_1RA0LF_---1RF_0RG1LB_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_4677_06 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LE0LD_1LB0RE_0LF1RF_1RG---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_4677_07 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LE0LD_1LB1RG_0LF1RF_1RG---_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4677_08 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RF0LD_1RA1LG_---1RF_0RD1LD_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4677_09 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RF0LD_1RA1LG_---1RF_0RD1RB_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4677_10 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RG0LD_1LA1LF_1RA1RE_---0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_0LG0RD_1RA1RF_1LA1LE_---0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4677_11 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RG0LD_1RA1LF_---1RD_0LB0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_0LG0RD_1LA1RF_---1LD_0RB0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1101 d1a=1101 *)
Lemma sbc7_4677_12 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RE---_0LA0RF_0RG1RG_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1101 d1a=1101 *)
Lemma sbc7_4677_13 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RE---_0LA0RF_0RG1RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_4677_14 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RE---_0LA0RF_0RG1RG_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
