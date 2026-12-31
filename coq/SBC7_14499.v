(* SBC7_14499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14499_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF1RD_---0RE_1LC0LB_1RA1LG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14499_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG0LD_1RA1LE_0RF0LB_0LE1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA0LE_0RF0RG_1LE0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14499_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RE1LF_0RG---_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RE1LF_1RF0LG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LF_1LC1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_0LB0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_0LB0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF0LG_0RE1LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF1LG_0LB0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF1LG_0LB0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF1LG_0LB0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_0RF1RG_0LB0LE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_13 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1LE_1RF0LF_1LC1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14499_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_0RG---_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
