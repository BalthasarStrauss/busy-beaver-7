(* SBC7_14163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14163_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RC_1LE0RA_1RC1LF_0LD1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LC_1RE0LA_1LC1RF_0RD1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14163_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RF_1LB1RG_1LC1LB_1RA0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14163_02 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA0LB_1RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14163_03 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LE0RA_1RC1LF_0LD0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RE0LA_1LC1RF_0RD0RB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14163_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LE0RA_1RF1LF_0LD0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0LG_1RE0LA_1LF1RF_0RD0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14163_05 : ~halts (TM_from_str "1RB0LF_0RC0LF_0RD1LG_1LE1RB_1LA0LA_1LA1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_0LD1RG_1RE1LB_1RA0RA_1RA1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D A E [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14163_06 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD0RD_0LE1RB_1RB1LC_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_1RD0LD_0RE1LB_1LB1RC_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14163_07 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RB_0LE0RA_1RB1LC_0LD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_1RD1LB_0RE0LA_1LB1RC_0RD1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14163_08 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0LA_1RE1LE_1LC0LG_1LC---_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14163_09 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RF_1RE0LB_1LA0RB_0RE0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14163_10 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RF_1RE0LD_1LA0RB_0RE1RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14163_11 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD0LA_0RE1LB_1LE1RF_---1LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RG_0LD0RA_0LE1RB_1RE1LF_---1RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_14163_12 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD0LC_1RE0LB_1LA1RC_1LE1LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14163_13 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD0LE_1RE0RC_1LA1RB_1LB0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14163_14 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD0LE_1RE0RC_1LA1RB_1LB1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
