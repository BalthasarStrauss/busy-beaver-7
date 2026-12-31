(* SBC7_14333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14333_00 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC1RF_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC1LF_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14333_01 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LA1RD_0LE0LB_0LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LG_1RA1LD_0RE0RB_0RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14333_02 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LE1RD_0RE0RD_1LF1RC_0LA---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14333_03 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LF1LD_0LE0RB_1LB---_0RA0RB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14333_04 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LF1LD_0LE1LG_1LB---_0RA0RB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14333_05 : ~halts (TM_from_str "1RB0LG_0LC1RG_1LF1LD_0LE1RF_1LB---_0RA0RB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14333_06 : ~halts (TM_from_str "1RB0LG_0LC1RG_1RA1LD_0LE0RB_0RF1LC_1LB---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14333_07 : ~halts (TM_from_str "1RB0LG_0LC1RG_1RE0LD_1LC1RD_---1RF_1RG0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14333_08 : ~halts (TM_from_str "1RB0LG_0LC1RG_1RF1LD_1LE0RB_0LC1LF_0RD---_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LG_1LF1RD_1RE0LB_0RC1RF_0LD---_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14333_09 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RC_1RE1LF_0RF0LA_1LG1LB_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LC_1LE1RF_0LF0RA_1RG1RB_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14333_10 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RE_1RE1RA_0RF1LA_1LD1RG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14333_11 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LB_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RB_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14333_12 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LB_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RB_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14333_13 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LB_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RB_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_14333_14 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1LE0RA_0LA1LD_1RC0LB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LF_1RE0LA_0RA1RD_1LC0RB_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
