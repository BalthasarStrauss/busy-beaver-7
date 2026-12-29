(* SBC7_5668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5668_00 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5668_01 : ~halts (TM_from_str "1RB0RD_1RC---_1LA0RF_1LE0LD_1RC0LF_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RA0LF_1RE0RD_1LC0RF_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5668_02 : ~halts (TM_from_str "1RB0RD_1RC---_1LC1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5668_03 : ~halts (TM_from_str "1RB0RD_1RC---_1LC1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5668_04 : ~halts (TM_from_str "1RB0RD_1RC---_1LC1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5668_05 : ~halts (TM_from_str "1RB0RD_1RC---_1LC1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5668_06 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RA_1RF1LE_1LG0LD_1RA0LF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LA_1LF1RE_1RG0RD_1LA0RF_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5668_07 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RF_0LE1LE_0LG0RF_0RG0LC_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_5668_08 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RF_1RC0LE_1LC0LD_1RG1LG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LF_1LC0RE_1RC0RD_1LG1RG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_5668_09 : ~halts (TM_from_str "1RB0RD_1RC---_1LD1RF_1RC0LE_1LC0LD_1RG1LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1RD1LF_1LC0RE_1RC0RD_1LG1RG_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5668_10 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LC_1LE0RF_1RF1LC_0LD1RG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5668_11 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0LD_0RE1LF_1LF1RG_0LC0RA_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000000 d1=100000 d1a=10001 *)
Lemma sbc7_5668_12 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RA_1RE0LF_1LD1RG_1LE0LD_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_1LD0LA_1LE0RF_1RD1LG_1RE0RD_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [1;0;0;0;0;0] [1;1;1;1;1;1] [1;0;0;0;1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5668_13 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_0RE1LF_1LF1RC_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5668_14 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LC_1RE0LF_0LD0RF_0RA1LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
