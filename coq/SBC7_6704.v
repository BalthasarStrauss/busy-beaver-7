(* SBC7_6704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=01 *)
Lemma sbc7_6704_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LB_1RE1RD_0RB0RF_1LC0RA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6704_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LB_1RE1RD_0RF0RF_0RA0LE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6704_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_0LE0LB_1RD0RF_1RA---_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6704_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE0LB_1RB0RF_1RG---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6704_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE0LC_1RB0RF_1RG---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6704_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE1RA_0LD0RF_1RG---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6704_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LC_1RE1RA_1RB0RF_1RG---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6704_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LD_1LE0LB_1LF---_1RA0RF_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6704_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA0LD_1LE0LB_1LF---_1RA0RF_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=00 d1a=01 *)
Lemma sbc7_6704_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LB1LA_1RA0RE_0RF1RD_0LB---_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=00 d1a=01 *)
Lemma sbc7_6704_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LB1LA_1RA0RE_1RF1RD_0LB---_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6704_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LB_1RE1LD_0RA1RF_0LB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6704_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LC_1RE0LC_0RF0RF_1RA0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6704_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LC_1RE0LC_1LD0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6704_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LD0LC_1RE0LC_1LD0RF_1RA0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
