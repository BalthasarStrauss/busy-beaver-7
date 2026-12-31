(* SBC7_16784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16784_00 : ~halts (TM_from_str "1RB1RC_1LC1LC_0RG0LD_1RE1LA_0RF---_1LG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16784_01 : ~halts (TM_from_str "1RB1RC_1LC1LC_1LE0RD_0RF0LC_1RF1LA_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16784_02 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RF0LD_0RE1LA_0LC0RF_0RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16784_03 : ~halts (TM_from_str "1RB1RC_1LC1LC_1RF0LD_0RE1LA_0LC0RF_0RG---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16784_04 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LG0LD_1RA0LB_---0RF_1RA0RF_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RG0RD_1LA0RB_---0LF_1LA0LF_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B C [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16784_05 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LG0LD_1RA0LF_1RA0RE_1LC---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RG0RD_1LA0RF_1LA0LE_1RC---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F C [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16784_06 : ~halts (TM_from_str "1RB1RC_1LC1LE_0LG0LD_1RA0LF_1RA0RE_1RC---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0RG0RD_1LA0RF_1LA0LE_1LC---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_16784_07 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD1LB_0RA1RD_0LB0LF_1LD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD1RB_0LA1LD_0RB0RF_1RD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_16784_08 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD1LB_0RA1RD_0LB0LF_1RC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD1RB_0LA1LD_0RB0RF_1LC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_16784_09 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RD1LB_0RA1RD_0LB0LF_1RD0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0LD1RB_0LA1LD_0RB0RF_1LD0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010111 d1=010110 d1a=- *)
Lemma sbc7_16784_10 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RF1LD_1LE1RF_0LB0LG_0RA0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_0LF1RD_1RE1LF_0RB0RG_0LA0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [1;0;0] [1] [0;1;0;1;1;1] [0;1;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16784_11 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG1RD_0RA0LB_0LF---_1RD0LD_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_16784_12 : ~halts (TM_from_str "1RB1RC_1LC1LE_1LF0LD_1LE1RG_1LB1LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1RF0RD_1RE1LG_1RB1RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01101 d1=01001 d1a=01 *)
Lemma sbc7_16784_13 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_1RA0RC_0RD0LF_0LG1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_0RG1RB_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;1;1;0;1] [0;1;0;0;1] [1;1;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=10101 d1=00101 d1a=- *)
Lemma sbc7_16784_14 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_1RA0RC_0RD0LF_1LG1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_1RG1RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C C G [0] [1] [1] [1] [1;0;1;0;1] [0;0;1;0;1] [1;1;1;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.
