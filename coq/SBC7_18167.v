(* SBC7_18167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_00 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LD_1LC1RF_1RG0LD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18167_01 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LE_1LC1RF_1RG1LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_02 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LG_1LC1RF_1RG0LD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18167_03 : ~halts (TM_from_str "1RB---_0LC0RC_0LF1RD_0RE0RA_1LC1RF_1RB0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18167_04 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_0RE0LB_1RF1LA_1LD0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18167_05 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LC_1RD0RE_1RF1LB_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_06 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LB_1LB1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_07 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LB_1LB1RF_0RB0RG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_08 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LB_1LC1RF_0RB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_09 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LF_1LF1RG_0LC1RA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_10 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LF_1LF1RG_0LC1RC_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_11 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LF_1LF1RG_0LC1RF_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_12 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB0LG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18167_13 : ~halts (TM_from_str "1RB---_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB1RA_0LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18167_14 : ~halts (TM_from_str "1RB---_0LC0RE_0LE0RD_1LB0LA_1RF1RG_1RA0LD_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;1;0] 15000%N. Qed.
