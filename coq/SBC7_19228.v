(* SBC7_19228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RE0LC_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19228_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RF0LB_1RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19228_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LF0LD_1RA1LE_0RF1LE_1RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC---_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LB_0RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LB_1LC0LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LB_1RB0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LE_0LB0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LE_1LE0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LF_1LC0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF0LF_1LC0LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF1LE_---0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19228_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF1LE_0RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19228_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA0LD_1RA1LE_0RF1LE_1RB0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
