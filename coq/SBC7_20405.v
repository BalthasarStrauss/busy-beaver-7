(* SBC7_20405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20405_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RG0LD_0LE1LG_0RF0LB_1RD---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20405_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_1LE1RE_1LA0LD_0RG0LB_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20405_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_0RE0LF_1RE0RB_1RA1LC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20405_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_0RE0LF_1RE0RB_1RA1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20405_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_1LB1LC_1LF0RF_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20405_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0LD_1LB1LC_1RA1RE_0RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_0LB1LC_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_0RB1LC_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_0RE1LC_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_1LC1LC_0RA0RB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_1LC1LC_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_1RD1LC_0RA0RB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_1RD1LC_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20405_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_1RF1LC_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20405_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE0RE_0RA0LB_0RA1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
