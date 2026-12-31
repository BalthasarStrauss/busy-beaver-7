(* SBC7_19116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19116_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_0LB0LE_1RF0LG_1RA---_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19116_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_0RC0LE_1RF0LG_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19116_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_0RD0LE_1RF0LG_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19116_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_0RD0LE_1RF0LG_1RA---_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_19116_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_1RD1LC_1RA1RB_0RB1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19116_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE0LB_1RA1LG_0LA---_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19116_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE1LD_1RA0LB_0RB0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19116_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE1LD_1RA0LB_0RB1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19116_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_1LA0LB_1RA1RA_0RB0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19116_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RB0LD_1LA0LD_1RA1RG_0RB1LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19116_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19116_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19116_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19116_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19116_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
