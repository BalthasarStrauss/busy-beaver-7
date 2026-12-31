(* SBC7_15250.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15250) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15250_00 : ~halts (TM_from_str "1RB1LA_0RC0LB_1LD1RF_0LE0RA_1RB0LF_1RG1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_15250_01 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RD_1RE0RA_0LF0RG_0LA1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_15250_02 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RG_1RE0RA_0LF0RB_0LA1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_15250_03 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RG_1RE1LC_0LF0RB_0LA1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_15250_04 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RG_1RE1LF_0LD0RB_0LA1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_15250_05 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RG_1RE1LF_0LF0RB_0LA1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_15250_06 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RG_1RE1RB_0LF0RB_0LA1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_15250_07 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD1RG_1RE1RF_0LF0RB_0LA1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15250_08 : ~halts (TM_from_str "1RB1LA_0RC0LC_0RD0RA_1LE1LG_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_0LD0LA_1RE1RG_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15250_09 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15250_10 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RB1LG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LB1RG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15250_11 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_0LF0RB_1RF1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_0RF0LB_1LF1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15250_12 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD0RA_1LE---_1RF0RB_1LA1LG_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0RC_1RD0LA_1RE---_1LF0LB_1RA1RG_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15250_13 : ~halts (TM_from_str "1RB1LA_0RC0LC_1LD1RG_1LE1RA_0RB0RF_0RE1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15250_14 : ~halts (TM_from_str "1RB1LA_0RC0LD_0LD0RE_1RE1LG_1RF---_1LB0LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
