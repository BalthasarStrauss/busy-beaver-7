(* SBC7_14137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14137_00 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RE0LD_1LC1RD_1RF0RB_0RA0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14137_01 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RE1LD_1LB0RF_0RD0LA_0LC1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1LE1RD_1RB0LF_0LD0RA_0RC1LE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14137_02 : ~halts (TM_from_str "1RB0LF_0LC1LG_1RF1LD_1LE0RB_0LC1RA_0RD0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1LF1RD_1RE0LB_0RC1LA_0LD0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14137_03 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14137_04 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG1RG_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14137_05 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG1RB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14137_06 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LA0RD_1RE1LB_1LA0RD_1LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_0RA0LD_1LE1RB_1RA0LD_1RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14137_07 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_0RE0RB_1LF1LE_1LC0LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1RA0LD_0LE0LB_1RF1RE_1RC0RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14137_08 : ~halts (TM_from_str "1RB0LF_0LC1RB_1LA0RD_0RE0RB_1LF1LE_1LC0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1RA0LD_0LE0LB_1RF1RE_1RC0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14137_09 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RD0RD_1RE---_1LA0RG_1LA0LE_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A G B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14137_10 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LB1RE_0RD1LA_0RE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RB1LE_0LD1RA_0LE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14137_11 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE0RE_0RA0RF_0LC1LG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE0LE_0LA0LF_0RC1RG_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14137_12 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE0RF_0RA1LF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE0LF_0LA1RF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14137_13 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE0RF_0RA1LF_0LC1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE0LF_0LA1RF_0RC1LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14137_14 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE1LD_1LE1RA_0RA1LF_0LC0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LB_1LE1RD_1RE1LA_0LA1RF_0RC0LG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
