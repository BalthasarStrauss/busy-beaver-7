(* SBC7_16333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16333_00 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16333_01 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RD_1RC0RA_0RE0LF_1LG---_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16333_02 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RG_1LA1RD_0RC0LF_0LC1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LG_1RA1LD_0LC0RF_0RC1RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16333_03 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD1LF_1LE1RE_0RG0LA_---0LE_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=011 d1=010 d1a=- *)
Lemma sbc7_16333_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0LA_1LA1RC_1LD0LF_1LG0LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD0RA_1RA1LC_1RD0RF_1RG0RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B F [0] [0] [1] [0] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16333_05 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16333_06 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB1LF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB1RF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16333_07 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB1LG_0LA0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB1RG_0RA0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16333_08 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0LA_0LB1LG_0LA0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0RA_0RB1RG_0RA0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16333_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LF_0LC0RE_0LB1LF_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RF_0RC0LE_0RB1RF_0RA0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16333_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0LG_0LC0RE_0LB1LF_0LA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0RG_0RC0LE_0RB1RF_0RA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16333_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RG_0RF0LA_0LC1RD_1LG1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16333_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RG_0RF0LA_0LC1RD_1RA1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_16333_13 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RA_---1LA_0LF0LG_0RF0LA_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1LA_---1RA_0RF0RG_0LF0RA_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16333_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RG_1LE0RA_0RE0LF_0LB0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.
