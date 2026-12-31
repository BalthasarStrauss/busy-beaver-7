(* SBC7_16638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16638_00 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RE0RD_0LD1LB_1RG1RF_0RC0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_16638_01 : ~halts (TM_from_str "1RB1RB_1LC0LE_0LD1RD_1RA0RE_1LF0RG_0LB---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;1] [0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16638_02 : ~halts (TM_from_str "1RB1RB_1LC0LF_1LA1RD_1RG0RE_0RB0RG_0LD0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16638_03 : ~halts (TM_from_str "1RB1RB_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16638_04 : ~halts (TM_from_str "1RB1RB_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16638_05 : ~halts (TM_from_str "1RB1RB_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_16638_06 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RE0LD_1LB0RF_1RA0RD_1RE---_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_1LE0RD_1RB0LF_1LA0LD_1LE---_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_16638_07 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RG0LD_1RE0LB_1RF---_0RG0RE_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16638_08 : ~halts (TM_from_str "1RB1RB_1LC0RA_0LD1RC_1LG1RE_1LF0LF_1LB1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_0RD1LC_1RG1LE_1RF0RF_1RB1RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16638_09 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_1LA1LE_---0LF_1LB1LG_1LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_1RA1RE_---0RF_1RB1RG_1RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16638_10 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1RC_1LG1LE_1LF0LF_1LB1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1LC_1RG1RE_1RF0RF_1RB1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_16638_11 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RF1LD_0LE0RA_1LA1LG_---1RG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_1LF1RD_0RE0LA_1RA1RG_---1LG_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16638_12 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RB0RD_1RA1LE_0RE0LF_1LG---_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16638_13 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RA0LD_0RE0LF_1LF0RG_1RC1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16638_14 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RA0LD_1LE0LF_1LB0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LD_0LA0RD_1RE0RF_1RB0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
