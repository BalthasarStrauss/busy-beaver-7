(* SBC7_14892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14892_00 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14892_01 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14892_02 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14892_03 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14892_04 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14892_05 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1RE1LC_1RG0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14892_06 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RF_1LE0RB_1RE1LC_1RG0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14892_07 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA0RG_1LE0RB_1LC0LF_0RE0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14892_08 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RG_1RC0RB_1RB1LF_0LB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14892_09 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD1RG_0LA0RB_0LF---_0LB0LC_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14892_10 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD1RG_0LA0RB_0LF---_0LB0RD_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14892_11 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD1RG_0LA0RB_0LF---_0LB1RB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14892_12 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LD1RG_0LA1RE_0LF---_0LB0RB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14892_13 : ~halts (TM_from_str "1RB0RE_0RC1RD_1RD0LE_1LC0RG_0RF1RB_0LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14892_14 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
