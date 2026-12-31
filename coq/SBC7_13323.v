(* SBC7_13323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_13323_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF0LD_1LA0LB_1RA1LG_---1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13323_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF0LD_1RE1LC_0RC1RG_1RF1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13323_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RA1RD_0LF1LB_0RG0LD_1LA---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LA1LD_0RF1RB_0LG0RD_1RA---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13323_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RB0LD_1LA0LB_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_13323_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD1LD_0LE1LB_0RF1RG_1RE---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13323_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_0LE1RG_0RF0LB_1RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13323_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF1LD_1LA---_1RB0RF_1RB1LG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1LF1RD_1RA---_1LB0LF_1LB1RG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_13323_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_0LE1RG_0RF0LB_1RD---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13323_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1LF_1RF---_0RC0RC_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_13323_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LA0LD_1RD1RE_0RB0RG_0LE1RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13323_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD0LD_1LE0RA_1LA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RD0RD_1RE0LA_1RA0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13323_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD0RA_0RE1RB_1LA0RG_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13323_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13323_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE0LD_0RB---_1RD1LB_0LE1RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RE0RD_0LB---_1LD1RB_0RE1LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13323_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE0LD_0RB---_1RD1LB_0LE1RG_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RE0RD_0LB---_1LD1RB_0RE1LG_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F B D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
