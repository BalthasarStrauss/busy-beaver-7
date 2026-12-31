(* SBC7_18636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18636_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_1RG0RC_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18636_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_1RG0RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18636_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_---0RB_0RB1LC_1RG1RC_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18636_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_0RB1LC_1RD0LD_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18636_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE1LD_0RA0RF_1LA0RB_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_18636_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_0RE0LE_0RB0LG_1RE0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_18636_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_0RE1LC_0RB0LG_1RE0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18636_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_1RE1RA_0RB0RG_1RE0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_18636_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0LD_1RE1RA_0RB1RG_1RE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18636_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0RD_---0LE_0RB0RC_1RG0LA_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18636_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0RD_---0RE_0RB1LC_1RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18636_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0RD_0RB0LE_0RB0RG_1RD0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18636_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0RD_0RE0LE_0RB---_1RG0LA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18636_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0RD_0RE0LE_0RB0LG_1RE0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18636_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF0RD_0RG0LE_0RB0LC_1RE0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
