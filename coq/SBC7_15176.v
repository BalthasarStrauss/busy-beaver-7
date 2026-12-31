(* SBC7_15176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15176_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1LA0LG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15176_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1LA1LC_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15176_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA0LE_1LC---_1RG1LG_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15176_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA1LE_0RE0LC_0RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15176_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF0LD_1RA1LE_0RE0LC_0RA1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15176_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_0LF1LA_1LF1RE_0RC0RF_0LA---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15176_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RA0LD_0RE0LF_1LF0RA_1RC1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15176_07 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RA0LD_0RE0LF_1LF0RA_1RC1LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15176_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RA0LD_1RE0LF_0LE1RA_1LD1RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15176_09 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RE0LD_1RA0LB_1LA1LF_0LE---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15176_10 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RE0LD_1RA0LB_1RG1LF_0LE0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15176_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RE0LD_1RA1LE_0LF0LB_0RA1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15176_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RF0LD_1RA0LE_1LC0RF_1LF1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15176_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RF0LD_1RA0LE_1LC0RF_1LF1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15176_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RF0LD_1RA1LE_0RE0LC_0LB1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
