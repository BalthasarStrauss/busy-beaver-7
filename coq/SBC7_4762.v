(* SBC7_4762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_4762_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC0LE_1LF1RD_1LG0LB_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_4762_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC0LE_1LF1RE_0LG0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1101 *)
Lemma sbc7_4762_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LC0LE_1LF1RE_1LG0LB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4762_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1LE0RF_1LC0RB_0LA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4762_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0RE_0LF---_1LG---_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4762_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0RE_0LF---_1LG0LB_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4762_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0RE_0LF---_1LG0LB_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4762_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0RE_0LF---_1LG0LB_0RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4762_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0RE_0LF---_1RE1LG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4762_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0RE_0LF0LG_1RE1LF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4762_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0LF0LB_1LG1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4762_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RE0LF_0LG---_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4762_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RE0LF_0RG---_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4762_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RE0LF_0RG---_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4762_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RE1LF_0RF0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
