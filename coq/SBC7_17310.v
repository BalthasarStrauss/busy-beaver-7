(* SBC7_17310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17310_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17310_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0RE1RA_0RF0LB_0LB0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17310_02 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0RE1RA_0RF0LE_0LB0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17310_03 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0RE1RF_0RF0LB_0LB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17310_04 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0RE1RF_0RF0LB_1LD0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17310_05 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0RE1RF_0RF0LE_0LB0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17310_06 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0RE1RF_0RF0LE_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17310_07 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RG1RD_1RA0LE_0RG1RF_1LD---_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_17310_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1RE0LF_1RA0RD_0LA0LB_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_17310_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LA0LD_1LE0LB_1RB0LB_1RE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B E [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17310_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LB---_1RE0RB_0RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17310_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LB---_1RE0RB_0RA1LE_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17310_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LB0LD_1RE0RB_0RA1LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17310_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LB0LG_1RE0RB_1RA1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17310_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE0LD_0LB0RA_1RE0RB_1LG1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
