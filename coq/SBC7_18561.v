(* SBC7_18561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18561_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1LD_1RB0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18561_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF1LD_1LB---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18561_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF1LD_1LB---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18561_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LE_0LB1LD_1RA1RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18561_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LE_1LD0RA_0RA0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18561_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RB_0LD1LD_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18561_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RB_0LD1LG_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18561_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RD_0LD1LD_1RA0RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18561_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RG_0LD1LD_1RA1RE_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18561_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RF_1LA0LE_1LD---_0RA0RG_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18561_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RF_1RE---_1LA0LC_1RG0LC_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18561_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1LA_1LA1RD_0LD0RA_0RG---_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18561_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1RG_1LA0RE_0RF1LD_1RA1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F C [1] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18561_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LC1RD_1LG0RA_1LA1LC_1RG---_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18561_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0LA---_0RC0LB_0LF0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
