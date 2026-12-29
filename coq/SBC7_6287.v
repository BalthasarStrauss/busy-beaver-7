(* SBC7_6287.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6287) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6287_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF0LF_0RB0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6287_01 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF0LF_0RB0LG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6287_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF0LF_0RB1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6287_03 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF0LG_0RB---_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6287_04 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE0LD_1RA0LB_1RF1LG_0RB---_0LE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_6287_05 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE1LA_1RC0RE_1RD1RA_0LA0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6287_06 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG0RD_1LE0RE_1LA0LA_---0LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_0RG0LD_1RE0LE_1RA0RA_---0RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6287_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LG1LA_1RA0RE_0LD---_0RB1LC_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6287_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RA0LD_0LE0LD_1RF1LD_0RG---_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6287_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RA0LD_0LE0LD_1RF1LD_0RG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6287_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RA0LD_0LE0LD_1RF1LD_0RG---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6287_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RA0LD_0LE0LD_1RF1LD_0RG---_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_6287_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RB0LD_1RE0LG_1RA---_1RC0LA_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6287_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RD0LB_1LE0LD_1RA0LB_0RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6287_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_0RD0LB_1LE0LD_1RA0LB_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
