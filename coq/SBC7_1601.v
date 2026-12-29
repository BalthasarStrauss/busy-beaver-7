(* SBC7_1601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1601_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0LD_0RE1LF_1RA0LG_0RA---_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_1601_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0RB_1RE1RF_0LD0RA_0RB---_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1601_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_0RE1RD_1RB1LE_0LF1LF_1LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0LE1LD_1LB1RE_0RF1RF_1RA1LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1601_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_0RF1RD_0RC0RE_1LC0RG_0LA1LF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_1601_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_0RF1RD_0RC0RE_1LC0RG_0LA1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1601_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RA0RE_1RF---_0RB0RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1601_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RA0RE_1RF---_0RB0RG_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_1601_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RC0RE_1RF---_0RB0RG_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1601_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_0RB0RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1601_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_0RG0RF_0LE0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1601_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_0RG0RF_0LE0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1601_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_0RG0RF_0RA0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1601_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_0RG0RF_0RA0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1601_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_0RG0RF_0RA0RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1601_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE1RD_1RG0RF_0RA0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
