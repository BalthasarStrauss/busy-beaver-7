(* SBC7_13667.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13667) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA---_0RG0RE_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13667_01 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RB_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RB_0RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_03 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RG_0RE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_04 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RG_0RE1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_05 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_0RE0LB_0LA0RG_0RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_13667_06 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_1RD0LE_0LB0RF_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [0;1;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_07 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_1RE0LB_0LF---_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_08 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_1RE0LB_0RC---_0RG0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_09 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LA1RF_1RE0LB_0RC---_0RG0LB_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13667_10 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RC_0LE0RB_1RA0LF_1LG0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RD1LC_0RE0LB_1LA0RF_1RG0RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13667_11 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RE_1RB0LB_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_13667_12 : ~halts (TM_from_str "1RB0LD_0RC1LA_1LD1RF_0LE0RF_1LB0RC_0RB0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1RD1LF_0RE0LF_1RB0LC_0LB0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A E [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13667_13 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD0RC_1LE1RG_1RC1RF_---1LB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13667_14 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD0RG_0RE1LF_1LF1RA_0LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
