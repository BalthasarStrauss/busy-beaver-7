(* SBC7_19942.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19942) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19942_00 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19942_01 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC1RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19942_02 : ~halts (TM_from_str "1RB1LG_0LC1RF_1RF1RD_1LE---_1LA0LE_1LB0RA_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_1LF1LD_1RE---_1RA0RE_1RB0LA_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19942_03 : ~halts (TM_from_str "1RB1LG_0LC1RG_1LB0LD_1RE0LA_0RF---_0RB0RE_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19942_04 : ~halts (TM_from_str "1RB1LG_0LC1RG_1LB0LD_1RE0LA_0RF1LF_0RB0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19942_05 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1RA_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19942_06 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RB_1RE0LA_0RF1LC_1LG1RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19942_07 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RD_1RE0LA_0RF---_1LG1RA_0LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19942_08 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RD_1RE0LA_0RF1LC_1LC1RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19942_09 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RD_1RE0LA_0RF1LC_1LG1RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19942_10 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RD_1RE1LG_0RF0LE_1LC1RA_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19942_11 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RE_0LE0LE_0LA1RF_0RG0LD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LE_0RE0RE_0RA1LF_0LG0RD_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19942_12 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RE_0LE0RC_0LA1RF_0RG0LD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LE_0RE0LC_0RA1LF_0LG0RD_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19942_13 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RE_1RC0LE_0LA1RF_0RG0LD_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LE_1LC0RE_0RA1LF_0LG0RD_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19942_14 : ~halts (TM_from_str "1RB1LG_0RC---_0LD0RF_0RE0LF_1LF0RF_0LA1RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_0RD0LF_0LE0RF_1RF0LF_0RA1LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
