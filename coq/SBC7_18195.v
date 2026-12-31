(* SBC7_18195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_18195_00 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LD_1RE0LF_1RB0RA_0LG1RC_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18195_01 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LB_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18195_02 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18195_03 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LB_1RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18195_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LB_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18195_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LC_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18195_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RG0LB_1RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18195_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RG1LF_1RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18195_08 : ~halts (TM_from_str "1RB---_1LC0RD_1RC0LD_0RE0LF_1LC0RA_1RG0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18195_09 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0LG_0RF0LB_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18195_10 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RG0LB_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18195_11 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RG0LF_0LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18195_12 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RG0LF_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18195_13 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RG0LG_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18195_14 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RG1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
