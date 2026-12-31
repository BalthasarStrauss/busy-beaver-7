(* SBC7_18572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18572_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RD_0LA1RG_1LA1RE_1LC---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18572_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LE_0LC---_1LA1RG_1RF1RA_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18572_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LE_0LC0RA_1LA1RD_1RG1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18572_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD1LE_0LC0RG_1LA1RD_1RF1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18572_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_0RE0RA_0LF1LF_1LA0RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18572_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_1LA0RA_0LF1LD_0RC0RB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18572_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_1LA0RA_0LF1LD_0RC0RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18572_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_1LA0RA_0LF1LD_1LA0RB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18572_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_1LA0RA_0LF1LF_1LA0RB_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18572_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD---_1LA0RA_0LF1LF_1LA0RD_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18572_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LF_1RE0LA_0RF0LE_1LC1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18572_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0LF_1RE0LA_0RF1LC_1LC1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18572_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1LD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18572_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1LD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18572_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RF_0LA---_0LB0LC_1RA0LC_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.
