(* SBC7_17126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17126_00 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LE0LG_1RA0RC_0RG0RA_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17126_01 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LE0RG_0RA1LB_0RG0LE_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_1RE0LG_0LA1RB_0LG0RE_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17126_02 : ~halts (TM_from_str "1RB1RF_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE0RD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_03 : ~halts (TM_from_str "1RB1RF_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB0RD_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB0LD_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17126_04 : ~halts (TM_from_str "1RB1RF_0LC---_1RG1LD_1LE0LB_1RA0RC_0RE0RA_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17126_05 : ~halts (TM_from_str "1RB1RF_0LC---_1RG1LD_1LE0LB_1RA0RC_0RE0RA_1LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_06 : ~halts (TM_from_str "1RB1RF_0LC0LA_0LE0LD_1LC1LG_1LA---_1RD0LB_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RA_0RE0RD_1RC1RG_1RA---_1LD0RB_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_07 : ~halts (TM_from_str "1RB1RF_0LC0LA_0RE0RD_0LC---_1LA0RF_0RG0LF_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_08 : ~halts (TM_from_str "1RB1RF_0LC0LA_0RE0RD_0LE---_1LA0RF_0RG0LF_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_09 : ~halts (TM_from_str "1RB1RF_0LC0LA_0RE1LD_0LC0RB_1LA0RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_10 : ~halts (TM_from_str "1RB1RF_0LC0LA_0RE1RD_1RE---_1LA0RF_0RG0LF_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_11 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LA0RD_0RE---_1LC1RG_0RE0LF_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17126_12 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LA0RD_0RE---_1LC1RG_0RE0LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_13 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LA0RD_0RE---_1LC1RG_0RE0LF_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17126_14 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LA0RD_0RE---_1LC1RG_0RE0LF_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
