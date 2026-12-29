(* SBC7_649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_649_00 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_0RE0RB_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_649_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_0RE1LE_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_649_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_0RE1LG_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_649_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LF_1RB0RA_1LC1RG_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_649_04 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LF_1RB0RA_1LC1RG_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_649_05 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LF_1RB1RA_1LD1RC_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_649_06 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LG_0RF1RA_1LD0LE_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_649_07 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LG_0RF1RA_1LD0LE_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_649_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LG_0RF1RA_1LD1LD_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_649_09 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LG_0RF1RA_1LE1LD_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_649_10 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LG_0RF1RA_1LE1LD_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_649_11 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LG_1RF1RA_1RA1RA_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_649_12 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE0LG_1RF1RA_1RA1RA_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_649_13 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LC_0LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_649_14 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LC_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
