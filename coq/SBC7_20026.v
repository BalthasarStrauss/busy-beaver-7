(* SBC7_20026.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20026) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20026_00 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_0LE1LC_1RC1RG_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20026_01 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_0LE1RD_0RC1LC_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20026_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_0LE1RD_0RC1LC_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20026_03 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_0RD1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20026_04 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_0RD1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20026_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_1RA1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20026_06 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_1RA1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20026_07 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20026_08 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_1RB1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_20026_09 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_1RE1RC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_20026_10 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RA0LD_1LE1LC_1RE1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_20026_11 : ~halts (TM_from_str "1RB1RA_1LC1RG_---0LD_1LE0RA_0LF1RG_1LG1LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20026_12 : ~halts (TM_from_str "1RB1RA_1LC1RG_0LA0RD_0RB1LE_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=1 *)
Lemma sbc7_20026_13 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LD0LD_0LE0RA_1LF0LB_1RA---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_20026_14 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LD0RC_1LE0RG_1LF---_1RA0RD_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [1] [1;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.
