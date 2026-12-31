(* SBC7_13501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13501_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LF_1LB0LB_0RG1LA_1RG---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RF_1RB0RB_0LG1RA_1LG---_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13501_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_0LB0LB_0RF1LD_1LB1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_0RB0RB_0LF1RD_1RB1LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13501_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_0RD0LB_0RF1LD_1LB1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_0LD0RB_0LF1RD_1RB1LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13501_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_1LA0LB_0RF---_1LD1RF_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_1RA0RB_0LF---_1RD1LF_1LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13501_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_1LA0LB_0RF---_1LD1RF_1RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_1RA0RB_0LF---_1RD1LF_1LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13501_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_1RC0LB_0RF---_1LD1RF_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_1LC0RB_0LF---_1RD1LF_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13501_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LG_1RC0LB_0RF1LD_1LB1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RG_1LC0RB_0LF1RD_1RB1LF_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13501_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RB_0RB1RB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13501_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RB_0RB1RB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13501_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RB_1RD0LB_0RF0LB_1RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13501_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RB_1RD0LB_0RF0RF_1RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13501_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RB_1RD0LB_1LB0RF_1RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13501_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RC_0RB1RB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13501_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RC_0RB1RB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13501_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1RC_1LB0LA_1RD1LF_0RG0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1LC_1RB0RA_1LD1RF_0LG0LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.
