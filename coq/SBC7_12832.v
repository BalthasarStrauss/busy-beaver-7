(* SBC7_12832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12832_00 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LG_0LE0LE_1LA1LC_0LF0RA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RG_0RE0RE_1RA1RC_0RF0LA_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RB0LG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_02 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RG0RG_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RG0RG_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_04 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1RG0RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_05 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RB0RG_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_06 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LE1RA_1LC1RE_1RB1RG_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_07 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1RE1RA_1LC1RE_1RB1RG_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12832_08 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0LF_1LE0LB_0RF1LC_1LD1LA_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0RD0RF_1RE0RB_0LF1RC_1RD1RA_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_12832_09 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LE_0LE0RD_1RA1LF_1LC0LC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RE_0RE0LD_1LA1RF_1RC0RC_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E C [0] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_10 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_0LE1RA_1LC1RF_0LG1RB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12832_11 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_0RE1RA_1LF1RB_1LC1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12832_12 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RE_1LE0LF_0LB0LD_0RC1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12832_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RE_1LE0LG_0LB1LF_0RF0LD_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12832_14 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0RE_1LE1LA_0LF1RB_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RC_0LD0LE_1RE1RA_0RF1LB_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
