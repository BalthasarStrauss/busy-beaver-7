(* SBC7_14779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_00 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0LD_0RE---_0RB1RC_1RG0LE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RA_0RE---_0RB1RC_1RG0LE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14779_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RA_0RE---_1LD1RF_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RA_1RE---_0RB1RC_0RG0LE_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_04 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_---0RE_0RB1RC_1RG0LE_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_05 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_0RB1RE_0LA---_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_0RE0LE_0RB---_1RG0LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_0RE0LE_0RB0LA_1RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF0RD_0RG0LE_0RB0LA_1RE0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14779_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_0RE---_0RB0LA_1RE0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_0RE---_0RB1RC_1RG0LE_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14779_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_1RE---_0RB0RC_1RE0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14779_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_1RE---_0RB1LC_1RG0LE_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14779_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RA_1RE---_0RB1RG_1RE0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14779_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LF1RD_---0RE_0RB1RC_1RG0LE_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
