(* SBC7_17103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17103_00 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0RC_1RF0RA_0RC---_1LB1RD_1LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17103_01 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RE_---0LA_0LE1LF_0LB0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD1LE_---0RA_0RE1RF_0RB0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17103_02 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD---_1LA0RE_0RF0LE_1LD0RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17103_03 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD---_1LA0RE_0RF0LE_1LD0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_04 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_0RG0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_05 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_0RG0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_06 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_1RG0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_07 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_1RG0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_08 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_1RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_09 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_1RG0LG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_10 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0LA_0LE---_0LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0LF_0LE---_0LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_12 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0LF_1LE---_1RC0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17103_13 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD0LG_1LE---_0LF0LB_1RF1RB_0LF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17103_14 : ~halts (TM_from_str "1RB1RE_1RC0RA_0RD1RG_0LE1LA_0LF0LB_0LA0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
