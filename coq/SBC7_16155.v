(* SBC7_16155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_16155_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD---_1RE1RF_1LD0LG_0RA0RE_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16155_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LB_0RE0RG_0LF0LD_1LA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16155_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LD_1LE1RG_0LF0LF_0LA0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16155_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LG_1LA1RF_0LF---_1RG0LC_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16155_04 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0LG_1LE1RF_0RE0LF_1RC0LA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16155_05 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RA_1RE1LF_0LA0LF_0RD1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_06 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RD_0RE0RG_0LF0LD_1LA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_07 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RD_0RE0RG_0LF0LD_1LA1LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_08 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RD_0RE0RG_0LF0LE_1LA1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_09 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RE_0RE1RG_0LF0LD_1LA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RE_1LA---_0LF0RA_0RG1RF_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16155_11 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RF_1RE1LA_0LD1LB_---0RG_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_12 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0RE---_0LF0LD_1LA0LB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_13 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0RE---_0LF0LD_1LA1LB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16155_14 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_0RE---_0LF0LD_1LA1RD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
