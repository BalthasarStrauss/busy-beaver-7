(* SBC7_14402.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14402) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14402_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14402_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD---_0LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14402_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14402_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RD---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14402_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RF0LD_0RE1LF_1LA1LC_0LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LF0RD_0LE1RF_1RA1RC_0RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14402_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RF0LD_1RE---_0LE1LA_1RB1LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LF0RD_1LE---_0RE1RA_1LB1RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14402_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RF0LD_1RE---_0LE1LA_1RB1LD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LF0RD_1LE---_0RE1RA_1LB1RD_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14402_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RF1LD_0LE---_0LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14402_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RF1LD_0LE---_1LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14402_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RG0LD_1LE---_1RB1LG_0RA0LC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LG0RD_1RE---_1LB1RG_0LA0RC_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14402_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RG1LD_0LE---_1LF0LB_1RG0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14402_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0RD_0LB1RE_0LC---_1LE0RC_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA0LD_0RB1LE_0RC---_1RE0LC_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14402_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0RD_0LE1LD_0RC1LF_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA0LD_0RE1RD_0LC1RF_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14402_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_0RE---_0RB0LC_1RB1LE_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_0LE---_0LB0RC_1LB1RE_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_14402_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1LD_1LE0LE_1LA---_0RA1RG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1RD_1RE0RE_1RA---_0LA1LG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
