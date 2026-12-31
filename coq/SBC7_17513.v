(* SBC7_17513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17513_00 : ~halts (TM_from_str "1RB---_1LC0RD_1LG0RD_1LF1RE_1RD0RA_0LC0RG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RG0LD_1RF1LE_1LD0LA_0RC0LG_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17513_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RA0LD_0LC1LE_0LF1LG_0LG0LG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LA0RD_0RC1RE_0RF1RG_0RG0RG_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17513_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_0RE1LF_0RB1LA_0LB0LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_0LE1RF_0LB1RA_0RB0RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17513_03 : ~halts (TM_from_str "1RB---_1LC0RE_0RE0LD_0LC0LF_1RA1LG_1LG0RE_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LE0RD_0RC0RF_1LA1RG_1RG0LE_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17513_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RA_0LE1LD_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LA_0RE1RD_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17513_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RA_1RB0RB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LA_1LB0LB_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17513_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0LD_1RD1RA_1RC1LG_1LE0LF_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RF0RD_1LD1LA_1LC1RG_1RE0RF_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17513_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LB_0LB0LE_0RA1LF_0LG0LF_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RB_0RB0RE_0LA1RF_0RG0RF_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17513_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LC_0LF0LE_0LC1LD_0LG0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD1RC_0RF0RE_0RC1RD_0RG0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17513_09 : ~halts (TM_from_str "1RB---_1LC0RE_1RD1LC_1LF0LE_0LC1LD_1LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LD1RC_1RF0RE_0RC1RD_1RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17513_10 : ~halts (TM_from_str "1RB---_1LC0RF_0RC0LD_1LE1LF_1RD0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LC0RD_1RE1RF_1LD0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17513_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LD_1LE1LF_1LA0LG_1RB1RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LD0RD_1RE1RF_1RA0RG_1LB1LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17513_12 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0RC_0LE1LF_0RB0LF_0LG0LA_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LD0LC_0RE1RF_0LB0RF_0RG0RA_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17513_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RF0LD_1LE1LA_0RD0LG_1RB1RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF0RD_1RE1RA_0LD0RG_1LB1LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17513_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RF1LD_1LE1LG_0RF1LG_1RD1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF1RD_1RE1RG_0LF1RG_1LD1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
