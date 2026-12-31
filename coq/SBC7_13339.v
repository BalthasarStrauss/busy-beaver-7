(* SBC7_13339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13339_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LG1LD_1LE0RA_1RB0RC_1RC0RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13339_01 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RA0LD_1LE---_0RF0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LA0RD_1RE---_0LF0RG_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13339_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RA0LD_1LE---_0RF0LG_0LG1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LA0RD_1RE---_0LF0RG_0RG1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13339_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RA0LD_1LE---_0RF0LG_0LG1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LA0RD_1RE---_0LF0RG_0RG1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13339_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RA0LD_1LE---_1RB0LG_0LG1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LA0RD_1RE---_1LB0RG_0RG1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_13339_05 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RD1LD_0LE0LA_1RA0LG_0LF0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LD1RD_0RE0RA_1LA0RG_0RF0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_13339_06 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF1LD_0LE---_1LA0LB_1LA1RG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF1RD_0RE---_1RA0RB_1RA1LG_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13339_07 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RG0LD_0LE1RC_1RF0LF_0RA1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13339_08 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RG0RD_1LA0LE_0LD0RG_1LE1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0LG0LD_1RA0RE_0RD0LG_1RE1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13339_09 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD1LC_0RE1LA_0LA0RD_1LF0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD1RC_0LE1RA_0RA0LD_1RF0RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C D [0] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_13339_10 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD1LD_0LE0LA_1RA0LG_0LF0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD1RD_0RE0RA_1LA0RG_0RF0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13339_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RA0RD_1LA0LE_0LD0RG_1LE1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_1LA0LD_1RA0RE_0RD0LG_1RE1RA_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13339_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RC1RD_1RG0RE_0LF1RG_1LA---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13339_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RC1RD_1RG1RE_0LA0LG_1LA---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13339_14 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RD0LD_1LE1RE_0RA0RG_0RG---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.
