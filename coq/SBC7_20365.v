(* SBC7_20365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC0LE_1RB1RF_1LE1LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=000 d1a=001 *)
Lemma sbc7_20365_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC0RE_1LF0RB_1LF1LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;1;0] [0;0;0] [1;1;1] [0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_20365_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_---1LF_1RB1LB_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [1] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20365_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_0LF1LE_1RF1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20365_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_0LF1LE_1RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1LF1LE_1RB1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1LF1LE_1RB1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1LF1LE_1RB1RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20365_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1LF1LE_1RF1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1RB1LF_1LE0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1RB1LF_1LE1LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1RB1LF_1LE1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_20365_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1LE_1RB1RF_1LE1LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20365_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_0LF1RG_1LC1LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=011 d1a=011 *)
Lemma sbc7_20365_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LC1RE_1LF0RB_1LC1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0;0] 15000%N. Qed.
