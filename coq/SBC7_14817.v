(* SBC7_14817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_14817_00 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LD1LC_1RA0LF_0RF0RF_0LG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RD_1RD1RC_1LA0RF_0LF0LF_0RG0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14817_01 : ~halts (TM_from_str "1RB0RE_0LC1LE_0RG0LD_0LE---_1RF1LB_0RB0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_0LG0RD_0RE---_1LF1RB_0LB0RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14817_02 : ~halts (TM_from_str "1RB0RE_0LC1LE_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14817_03 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LD1LC_0RB0LF_1RA0RD_1RB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RD1RC_0LB0RF_1LA0LD_1LB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_14817_04 : ~halts (TM_from_str "1RB0RE_0LC1LE_1LF1LD_0RA0LG_0RF1LF_1RA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1RF1RD_0LA0RG_0LF1RF_1LA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14817_05 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RA0RD_1LB---_0RG0RF_1RE1LC_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14817_06 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RG0LD_0LE---_1RF1LB_0RB0LA_1LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RE_1LG0RD_0RE---_1LF1RB_0LB0RA_1RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14817_07 : ~halts (TM_from_str "1RB0RE_0LC1LF_0LD1LC_1RD1RA_1RF0RD_0RA0LG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14817_08 : ~halts (TM_from_str "1RB0RE_0LC1LF_0RA0RD_1RE---_0LB1RF_0LG0RG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14817_09 : ~halts (TM_from_str "1RB0RE_0LC1LF_0RG0LD_1RE---_1LB0RA_0LB1LG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RF_0LG0RD_1LE---_1RB0LA_0RB1RG_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B F [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14817_10 : ~halts (TM_from_str "1RB0RE_0LC1LF_1LD0RD_1RE0LF_1LB0RF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RF_1RD0LD_1LE0RF_1RB0LF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14817_11 : ~halts (TM_from_str "1RB0RE_0LC1LG_0LD1RC_0LF0RE_1LB0RG_1RF0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14817_12 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LD0LC_1RA0LE_1LC1RF_0RB0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_1RD0RC_1LA0RE_1RC1LF_0LB0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14817_13 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LD0RB_1RA0LE_1LC1RF_0RB0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RG_1RD0LB_1LA0RE_1RC1LF_0LB0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_14817_14 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LE0RD_1RE---_0LF1RG_0LG1LB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
