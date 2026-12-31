(* SBC7_11410.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11410) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_11410_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_0RG1RF_1LA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11410_01 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_1LB1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_11410_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_1LF1RF_1RG0LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_11410_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_1LF1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_11410_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_1LG1RF_1RF0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_11410_05 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LE1LC_1RD1RF_0RG0RA_---0LE") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat D A G [0] [0] [1;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11410_06 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_---0RF_1RF0RA_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11410_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_---1RF_1RF0RA_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_11410_08 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_---1RF_1RF0RA_1LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11410_09 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_1RF0RE_---0RA_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11410_10 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_1RF1RE_---0RA_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_11410_11 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RE_1LG1LC_1RF1RE_---0RA_1LE1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_11410_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RG_1LG0RE_0LF---_1LC0RA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_11410_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1LA_0LC0RE_1RF---_1LF0RG_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11410_14 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1LA_1LF0RE_1RC0RB_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB1RA_1RF0LE_1LC0LB_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
