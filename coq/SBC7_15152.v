(* SBC7_15152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_00 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_0RE0LD_1LF0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_01 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_0RE1RF_1LF0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_02 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_1RE0LB_1LE0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_03 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_1RE0LD_1LE0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_04 : ~halts (TM_from_str "1RB0RG_0RC1LF_0LD1RA_1RE0RG_1LE0RB_0LA0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_15152_05 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD---_0LE0LB_1RF0RA_0RG0LF_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_06 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE0RB_1RB0LB_0LE0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_07 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1LB_1RB1LD_---0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_08 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1LB_1RB1LD_0RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_09 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1LF_1RB1LD_0RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_10 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1RA_1RB1LD_---1LD_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_11 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1RA_1RB1LD_0RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_12 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1RA_1RF1LD_0RC0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15152_13 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1RF_1RA1LD_0RA0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15152_14 : ~halts (TM_from_str "1RB0RG_0RC1LF_1LD1RA_0LE1RF_1RB1LD_---0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
