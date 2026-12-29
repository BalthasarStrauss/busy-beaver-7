(* SBC7_586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_586_00 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RE0LC_1LF0RG_1RE0LB_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_01 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RE0LD_1LF0RG_0LB0LB_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RE0LD_1LF0RG_0LB0RD_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_03 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LC_1LB0RF_1RC1RA_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LC_1LB0RF_1RC1RA_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_586_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LC_1LB0RF_1RC1RA_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LC_1LB0RF_1RC1RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_07 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LC_1LB0RF_1RC1RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_586_08 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LC_1LB0RF_1RC1RA_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_09 : ~halts (TM_from_str "1RB---_1LC0LB_1RE0RD_0RG0LC_1LB0RF_1RC1RA_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_10 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1RD_0LG1LB_1LC0RF_1RC1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_11 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1RD_0RE1LB_1LC0RF_1RG1RA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_12 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1RD_1RF1LB_0LC0RD_1LB0RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_13 : ~halts (TM_from_str "1RB---_1LC0LB_1RE1RD_1RF1LB_0LC0RD_1LC0RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_586_14 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE0LA_1LF1RB_1LB0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE0RA_1RF1LB_1RB0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
