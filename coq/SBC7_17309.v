(* SBC7_17309.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17309) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17309_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE1RD_0RA1LE_1RA0LF_1LE0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17309_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LF1RD_1RE0LE_0RA1LF_0LD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17309_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RA1LD_0RE1RF_0RF0LE_0LB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17309_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1LC1RB_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17309_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RB0LD_1LC1RD_1LF---_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17309_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF1RA_0LE0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17309_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF1RA_0LE0RF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17309_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LA1LC_1RF1RA_0LE1RF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17309_08 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LE1LC_1RF1RA_0LE0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17309_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LE1LC_1RF1RA_0LE0RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17309_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LE1LC_1RF1RA_0LE1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17309_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC0LD_1LE1LC_1RF1RA_1RB1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17309_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC1LD_0RE1RF_0RF0LB_0LB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17309_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC1LD_0RE1RF_0RF0LB_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17309_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RC1LD_0RE1RF_0RF0LB_1LD0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
