(* SBC7_19541.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19541) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19541_00 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_01 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_02 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LF0LD_1RE1LC_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_03 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LF0RD_---0RE_0RB1RG_1RE0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_04 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LF0RD_0LA0RE_0RB---_1RG0LG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_05 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LG0RD_0RB1RE_0LF---_0RC0LD_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_06 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LG0RD_0RB1RE_1LB---_0RC0LA_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19541_07 : ~halts (TM_from_str "1RB1LC_1LC1RF_0RD1LC_0RA0LE_1LA0RG_1RE---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_08 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RA0LD_1RE0LA_0RB---_0RG0LA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19541_09 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RE0LD_1LC0RG_0RD0RA_0RE0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19541_10 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RE0LD_1LC1RG_0RD0RA_0RE0LF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19541_11 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LE0RD_1RA1RC_1LF0LE_1RC1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_0RE0LD_1LA1LC_1RF0RE_1LC1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_12 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19541_13 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19541_14 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
