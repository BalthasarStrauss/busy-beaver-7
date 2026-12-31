(* SBC7_17141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17141_00 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LE1RD_0RC---_0LF0LA_0RG0LC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17141_01 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LE1RD_0RC---_0LF0RB_0RG0LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17141_02 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LE1RD_0RC---_0LF0RB_0RG0LC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17141_03 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LE1RD_0RC---_0LF0RG_0RG0LC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17141_04 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LF0RD_1RE0LC_0LA0RE_1LD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1RF0LD_1LE0RC_0RA0LE_1RD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17141_05 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LF1LD_1RE0LA_1LC1RC_0RD0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F B [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17141_06 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LF1RD_1LE0LD_---1LC_1RG0RE_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17141_07 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LG1LD_1LE0LB_1RA0RC_1RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17141_08 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LG1LD_1LE0LB_1RA0RC_1RE0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17141_09 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RE1LD_0LC0RE_0RA0LA_0RD---_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17141_10 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RE1LD_1LE---_0RA1LG_0RB0LE_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LE1RD_1RE---_0LA1RG_0LB0RE_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17141_11 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RG1LD_1LE0LB_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17141_12 : ~halts (TM_from_str "1RB1RF_0LC1LA_1RD0LD_0RE1LB_1LB1RC_0RE0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17141_13 : ~halts (TM_from_str "1RB1RF_0LC1LA_1RD1LC_1RA0LE_0LA0LC_0RD0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17141_14 : ~halts (TM_from_str "1RB1RF_0LC1LA_1RD1LC_1RA0LE_0RD0LC_0RD0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
