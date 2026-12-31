(* SBC7_17140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17140_00 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RD0RC_1LE1LA_0RC0LF_0LG0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17140_01 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RE0LD_1LA0RF_1LD1RG_---0LG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1LE0RD_1RA0LF_1RD1LG_---0RG_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17140_02 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RE1LD_0LC0RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17140_03 : ~halts (TM_from_str "1RB1RF_0LC0RF_0RA0LD_1LE---_1LF0LB_1LC1RG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_0LA0RD_1RE---_1RF0RB_1RC1LG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17140_04 : ~halts (TM_from_str "1RB1RF_0LC0RF_0RF0LD_0LE---_0RC1LB_1LG0RG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_0LF0RD_0RE---_0LC1RB_1RG0LG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_17140_05 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LF1LD_0LE0LB_0LC1RG_1RE1LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17140_06 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RG0LD_1LE1LG_0RA0LB_1RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_1LG0RD_1RE1RG_0LA0RB_1LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17140_07 : ~halts (TM_from_str "1RB1RF_0LC0RG_---1LD_1LE0RB_1RA0LA_0RC0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17140_08 : ~halts (TM_from_str "1RB1RF_0LC0RG_---1LD_1LE0RF_1RA0LA_0RC0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17140_09 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LC1LD_1LE1RG_1RA0RC_0RE0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17140_10 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LD1LC_1RE0LE_0RA0LC_1LD---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17140_11 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LE0RD_1LB0RE_1LF1RB_1RA---_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17140_12 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LE1LD_1LE1LB_1RA0RC_1RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17140_13 : ~halts (TM_from_str "1RB1RF_0LC0RG_0RD1RC_1LE1RA_0LA0LG_0LE---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17140_14 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LB1LD_1LE0LC_1RA0RC_0RE0RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
