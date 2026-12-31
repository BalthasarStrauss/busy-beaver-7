(* SBC7_19231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19231_00 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19231_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19231_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RG0LD_1RA0LE_0RF1RE_0LB---_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19231_03 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RG0LD_1RA1LE_0RE0LF_1LC---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=101 *)
Lemma sbc7_19231_04 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RG1LD_0LE0LB_0RF1RA_1LB0RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19231_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_---0LD_0LE---_1RD1LF_1RA1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19231_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD0LB_1LC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19231_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD0LB_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19231_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD0LF_1LC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19231_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19231_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD1RC_1LC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19231_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LD_1RA0LF_1RD1RC_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19231_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_0LE---_1RC1LF_1RA1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19231_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA0LE_1RD0LF_1LC0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19231_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA0LE_1RD0LF_1LC0RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
