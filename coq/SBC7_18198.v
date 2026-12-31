(* SBC7_18198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18198_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE1LF_1RB0RA_0RF0LG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18198_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE1LF_1RB0RA_0RF0LG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18198_02 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE1LF_1RB0RG_0RF0LB_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18198_03 : ~halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE1LF_1RB1RG_0RF0LB_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0011 d1a=01 *)
Lemma sbc7_18198_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1LA---_1RF1LG_0RB0RF_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;0;0;1] [0;0;1;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_18198_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1LA0LB_1RF1LG_0RB0RF_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_18198_06 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1LA0LB_1RF1LG_0RB0RF_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_18198_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1LA1LC_1RF1LG_0RB0RF_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_18198_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1LA1LC_1RF1LG_0RB0RF_1RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [0;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0011 d1a=011 *)
Lemma sbc7_18198_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1RA0LA_1RF1LG_0RB0RF_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;0;0;1] [0;0;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18198_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LE0RA_1RF0LB_0RB1RA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18198_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RA1LG_1RF0LB_0RB0RA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18198_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RA1LG_1RF0LB_1RB0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18198_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RA1LG_1RF0LB_1RB0RA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18198_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RA1RC_1RF0LB_0RB0RA_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
