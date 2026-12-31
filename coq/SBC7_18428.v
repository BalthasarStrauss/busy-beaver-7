(* SBC7_18428.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18428) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18428_00 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1LA1LF_0RA1RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18428_01 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1LE1LF_0RA1RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B F [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18428_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1RB1LF_0RA0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18428_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1RB1LF_0RA1LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18428_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1RB1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18428_05 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1RG1LF_0RA0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18428_06 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1RG1LF_0RA1LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18428_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RB0LE_1RG1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18428_08 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0RF0LE_0LC---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18428_09 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_0RF1LE_0LC0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18428_10 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1LD0LF_0LG---_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18428_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RA---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18428_12 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18428_13 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18428_14 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RD---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
