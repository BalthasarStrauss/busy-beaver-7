(* SBC7_15407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15407_00 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0LD_0RE---_1LA0LE_0RG1LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0RE0RD_0LE---_1RA0RE_0LG1RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15407_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0LD_0RE---_1LA0RB_0RG1LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0RE0RD_0LE---_1RA0LB_0LG1RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15407_02 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0LD_1LE---_1LA0LG_1RG0RC_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0RE0RD_1RE---_1RA0RG_1LG0LC_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15407_03 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0RD_1LC1RE_1RF0LA_0RD1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15407_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE1RD_0RC1LB_0RF0LG_1LG1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0RE1LD_0LC1RB_0LF0RG_1RG1LD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15407_05 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE1RD_1LA0LD_1RA0RG_1RE1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_15407_06 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RC1LD_0LE---_1LF0LB_1LG0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0LC1RD_0RE---_1RF0RB_1RG0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15407_07 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RE_0RG0LD_1RD---_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15407_08 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RE_0RG0LD_1RD---_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15407_09 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LC_1RD---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15407_10 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LC_1RD---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15407_11 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LC_1RD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15407_12 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LC_1RD---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15407_13 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LC_1RD---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15407_14 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LD_1RD---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
