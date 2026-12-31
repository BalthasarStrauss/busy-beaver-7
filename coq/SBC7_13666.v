(* SBC7_13666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LA1RF_1LF0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_01 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RE0LB_0LF0RG_1RG---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RF0LE_0RC1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13666_03 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RF0LE_0RC1RG_0LA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_04 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RF0LE_1RC0LG_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13666_05 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RF1LE_0RB1RA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_06 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RF1LE_1RB1RA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_07 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RF1LE_1RB1RA_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13666_08 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RG0RE_0LF---_0LB0RB_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_09 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_0RG1RE_0LF---_0RC0LF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13666_10 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RD_1RE0LE_0RC0LF_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13666_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0LE0LE_1RF0LB_0RG---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13666_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_0LE0LE_1RF0LB_0RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13666_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RA0LE_1RF0LB_0RG---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13666_14 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RE_1RA0LE_1RF0LB_0RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
