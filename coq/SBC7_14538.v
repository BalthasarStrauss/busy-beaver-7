(* SBC7_14538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14538_00 : ~halts (TM_from_str "1RB0RB_0LC0RF_0RF1RD_1LE0LC_1RA0LD_1RG---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14538_01 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RA1LD_1LE1RG_0LC0LC_0RB1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14538_02 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RD1LD_0RE0LF_0RG1RA_0LB---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14538_03 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RD1LD_0RE0LF_0RG1RA_0LB---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_04 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RF0LD_0LE---_0RF1LB_1LG0RD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LF_1LF0RD_0RE---_0LF1RB_1RG0LD_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_05 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RF0LD_0LE---_0RF1LB_1LG0RF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LF_1LF0RD_0RE---_0LF1RB_1RG0LF_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_06 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RF0LD_0RE0LD_1LB1RG_0RE---_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14538_07 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LF1RD_0RE1LD_1LC1RA_1LD1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14538_08 : ~halts (TM_from_str "1RB0RB_0LC0RG_0LF1RD_0RE1LD_1LC1RA_1RA1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_09 : ~halts (TM_from_str "1RB0RB_0LC0RG_1LD0RC_0LE---_0RF0LA_1LA1RF_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_10 : ~halts (TM_from_str "1RB0RB_0LC0RG_1LD0RC_0LE---_0RF0LA_1LA1RF_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_11 : ~halts (TM_from_str "1RB0RB_0LC0RG_1LF1RD_1RE0LG_0RC1LA_0LD---_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_12 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RD0LD_0RE0LD_1LB1RF_1LF1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14538_13 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RD1LD_0RE0LG_0RF0LE_1RA0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14538_14 : ~halts (TM_from_str "1RB0RB_0LC0RG_1RF0LD_0RE1RB_1LB1RC_0RE1LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
