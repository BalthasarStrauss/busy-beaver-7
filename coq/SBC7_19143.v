(* SBC7_19143.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19143) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_0LE0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_0LE0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_0LE1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_1RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_1RB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_1RB1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0LD_1LC1RD_0RA0RG_1RB1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19143_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_---0LB_1RF1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19143_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_0RB0LD_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19143_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_1LC0LD_1RF1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19143_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE0RD_1RG0LB_1RF1LC_0RB0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19143_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0LE0RA_1RF0LF_0RB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19143_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0RB0LD_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19143_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0RB0LF_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19143_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0RD0LB_0RA0RG_0LE0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
