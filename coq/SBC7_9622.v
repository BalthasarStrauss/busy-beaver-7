(* SBC7_9622.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9622) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9622_00 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LB_1RF1LE_0RE0LC_---0RA_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9622_01 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RA0LC_0RD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9622_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RA0LC_0RD1RF_1LB0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9622_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RA0LC_0RD1RF_1LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9622_04 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RA0LC_0RD1RF_1LG0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9622_05 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RC0LC_0RD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9622_06 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RC0LC_0RD1RF_1LB0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9622_07 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RC0LC_0RD1RF_1LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9622_08 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RC0LC_0RD1RF_1LG0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9622_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RF0LC_0RD1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9622_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RF0LC_0RD1RF_0RE0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9622_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RF0LC_0RD1RF_1LB0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9622_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RF0LC_0RD1RF_1LD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9622_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LE_1RF0LC_0RD1RF_1LG0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9622_14 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1LF_1LA1RD_1LB0LA_---1LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1RF_1RA1LD_1RB0RA_---1RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
