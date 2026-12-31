(* SBC7_13587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RE_1RF0RE_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13587_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LD---_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_0LD---_1RG0RF_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13587_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1LC---_0LB0RG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13587_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1LC---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD---_0LG0RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD---_0LG0RE_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD---_0LG0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD---_1LC0RG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD---_1LF0RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD0RA_0LE0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD0RG_0LE0RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD0RG_1LE0RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RG_0LF---_1RD1RF_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13587_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RG_1RF---_0RA0RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
