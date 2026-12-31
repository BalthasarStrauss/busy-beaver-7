(* SBC7_14920.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14920) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14920_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA1LD_0LB0LG_1RB---_1RG0LD_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA1RD_0RB0RG_1LB---_1LG0RD_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14920_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0LG_1RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14920_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0LG_1RA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14920_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0RG_1RA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14920_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LB_0RB0RG_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14920_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LD_0RB0RG_1RA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14920_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE1LB_0RB0LG_1RA1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14920_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE1RG_0RB1RB_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14920_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0RE0LB_1LB0RB_1RG1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14920_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_1LE0LB_0RB0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14920_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_1LE0LB_0RB1RG_1RA0LB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14920_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_1LE1LB_0RB0LG_1RA1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14920_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_0RF1RA_1RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14920_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_1RF1RA_1RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14920_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LB_1RE1LD_1RF1RA_1RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
