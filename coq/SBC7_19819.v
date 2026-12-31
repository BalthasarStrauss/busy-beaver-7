(* SBC7_19819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19819_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_1LA1LA_0RE0LD_1LB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19819_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE---_0LF0LF_1LA1RD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19819_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE0LD_0LF0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19819_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE0LD_1LD0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19819_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE0LE_1LD0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19819_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE0LF_1LD0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19819_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE1RE_1LD0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19819_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE1RF_1LD0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19819_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_1LA1LC_1RE0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19819_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_1LA1LC_1RF0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19819_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_1LA1RF_0LD0LD_0RE---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19819_11 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LA_1LB0RA_1RD0LF_0RD0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19819_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD1LG_1LE0RA_0RE0LF_1LG---_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19819_13 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD1RG_1LE1RF_0LF0RB_1RC0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19819_14 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0RA_0RG0LA_0RF0LF_0LG0LC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
