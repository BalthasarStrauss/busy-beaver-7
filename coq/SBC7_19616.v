(* SBC7_19616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_19616_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0RE1RC_0RF0LC_0LC0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19616_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RF_0RE0LD_1RD0LF_1LA0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19616_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RD_0LE0RA_1LA1RF_0RG---_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0LC_0RD0RF_0RG---_1LF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0LC_0RF0RA_1RG0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RF0RA_0RG0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RF0RA_1RG0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RG0RF_1RB---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RG0RF_1RB---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RG1RF_0LD---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_0RG0LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19616_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_0RG0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_0RG0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_1RG0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19616_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_1RG0LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
