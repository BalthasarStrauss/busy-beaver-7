(* SBC7_20299.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20299) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20299_00 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD0LE_0LE---_1LF0RA_1LA0LG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20299_01 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD0LE_1LB---_1LF0RA_1LA0LG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20299_02 : ~halts (TM_from_str "1RB1RF_0RC0RG_0RD0LE_1LB---_1LF1RD_1LA0LG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20299_03 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20299_04 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20299_05 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1LG0LF_0RC1LD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20299_06 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RE_0LE0LA_1RB0LF_1RC0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20299_07 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RE_0LE0LA_1RB0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20299_08 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0LE_0LC---_1LF0RA_1LA0LG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20299_09 : ~halts (TM_from_str "1RB1RF_0RC1LA_1LD0RD_0LE0LF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_20299_10 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD0RA_0LE---_1LG1LF_1LE0RB_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD0LA_0RE---_1RG1RF_1RE0LB_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20299_11 : ~halts (TM_from_str "1RB1RF_0RC1LD_0LC1LD_1LE0LC_1RA0RB_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20299_12 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA0LG_0RE1RD_1LF0RA_1LC---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20299_13 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1LA_0LE0RA_1RB0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20299_14 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1LE_0LE0RA_1RB0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
