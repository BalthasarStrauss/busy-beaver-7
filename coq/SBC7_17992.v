(* SBC7_17992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17992_00 : ~halts (TM_from_str "1RB---_1LC1RF_0RF0LD_1LE0RC_1RF1RG_0LD0RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17992_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LC_1RA0LE_0RA0LC_0RA0RG_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17992_02 : ~halts (TM_from_str "1RB---_1LC1RF_1RE1LD_0RE0LD_1RD0LB_0RG0RA_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17992_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RF1LD_0RE0LD_1RD0LB_0RG0RA_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17992_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_1RC0RB_0LF0RB_1LA0RB_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17992_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0RE_0LB0LB_1RD1LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_17992_06 : ~halts (TM_from_str "1RB---_1LC1RG_0RD1RC_1RE1RF_0LF0RA_1LG0RE_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17992_07 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0LD_0LE0RC_1RF0LF_0RA1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17992_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1RD_0RC1LC_1RB1RA_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17992_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1RA0LC_1RF1RA_1LD0RG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17992_10 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RF_1LB1RG_1LF0RD_0LG0LE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17992_11 : ~halts (TM_from_str "1RB---_1RC0LF_0RD---_1LE1RF_0LB0RG_1RG1LE_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17992_12 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_0RF0LE_1RD0LB_0RA1RB_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17992_13 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0LF_1RE0RG_1LC1RA_1LD1RF_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_17992_14 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_1RC0LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
