(* SBC7_7802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7802_00 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1LA_0RF0RB_0LA1RA_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7802_01 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1LA_0RF0RB_0LA1RA_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7802_02 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1LA_0RF0RB_0LA1RA_0RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7802_03 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1LA_0RF0RB_0LA1RA_0RB0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7802_04 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1LA_0RF0RB_0LA1RA_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7802_05 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1LA_1LF0RB_0LG1RA_0RD0RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7802_06 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1LA_1LF0RB_0LG1RA_0RD1RF_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7802_07 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1RD_0RG0LA_1RF1LC_0RB---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7802_08 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LE1RD_0RG0LA_1RF1RB_0RB---_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7802_09 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1RD_0RC1RE_0RF0RG_1LA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7802_10 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1RD_0RG0RE_1LF---_0RA1LG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=11 *)
Lemma sbc7_7802_11 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LG0LD_1RE0LA_1RB0RF_0RB---_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0011 d1a=11 *)
Lemma sbc7_7802_12 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LG0LD_1RE0LA_1RB1RF_0RB---_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7802_13 : ~halts (TM_from_str "1RB1LC_1LC1RD_0RD0LD_1RE0LA_0RB0LF_---0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7802_14 : ~halts (TM_from_str "1RB1LC_1LC1RD_0RD0LD_1RE0LA_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
