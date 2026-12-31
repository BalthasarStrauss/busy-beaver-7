(* SBC7_18224.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18224) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_18224_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_0LE0LC_1RF1RA_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18224_01 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LA0LC_0RF1RF_1RG0LG_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18224_02 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LA0LC_0RF1RF_1RG1RC_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G B [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18224_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RG_0LE0LD_0RF1RC_1LB0RA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18224_04 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RG_0LE0LD_0RF1RC_1LB0RA_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18224_05 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LC1RA_1LF0LG_0LE0LE_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18224_06 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LC1RA_1LF0LG_0LE0LE_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18224_07 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LC1RA_1LF0LG_0LE0LE_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18224_08 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LC1RA_1LF0LG_1RG0LE_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18224_09 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1RE0LG_1LC0RA_0RE0RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18224_10 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1RE0LG_1LC0RA_0RE1LC_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18224_11 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1RE0LG_1LC0RA_0RE1LD_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18224_12 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1RE0LG_1LC0RA_0RE1LD_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18224_13 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0LF_1RE0LG_1LC0RA_0RE1RG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18224_14 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RA_0LE0LD_1LB0LE_0RG1LD_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
