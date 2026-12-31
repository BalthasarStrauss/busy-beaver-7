(* SBC7_15592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15592_00 : ~halts (TM_from_str "1RB1LC_1LA---_0RD1LG_1LE0LC_1RF0LD_0RG0RE_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_0LD1RG_1RE0RC_1LF0RD_0LG0LE_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G G C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15592_01 : ~halts (TM_from_str "1RB1LC_1LA---_0RD1LG_1LG1RE_1RG0RF_0LE0RA_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A F [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_02 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LE_1RE0RA_1LG1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_03 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE0RA_0LG1RF_1RA0RE_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_04 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE0RA_1LD1RF_1RA0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_05 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE0RA_1LD1RF_1RA0RE_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_06 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE0RA_1LG1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_07 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RG_1RE0RA_1LG1RF_1RA0RE_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15592_08 : ~halts (TM_from_str "1RB1LC_1LA---_1LD1LF_1RE0LC_1RG0RF_1RE0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA---_1RD1RF_1LE0RC_1LG0LF_1LE0RD_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_09 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0RE_1RG0LC_1LF0LB_0LC1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15592_10 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1RE_0RA0RC_0RF0LE_0LA0RG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15592_11 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1RE_0RA0RC_0RF0LE_0LA0RG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15592_12 : ~halts (TM_from_str "1RB1LC_1LA0LA_1LD0LG_0LE---_1RF0RB_0RG1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15592_13 : ~halts (TM_from_str "1RB1LC_1LA0LB_1LD0RB_1RE0RA_0RG1RF_1LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15592_14 : ~halts (TM_from_str "1RB1LC_1LA0LC_0LD---_1RE1LF_0RF0LB_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
