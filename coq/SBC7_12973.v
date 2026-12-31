(* SBC7_12973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12973_00 : ~halts (TM_from_str "1RB---_1LC1LF_0RG0RD_0RE1LE_0LF0RA_1LG1RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_12973_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LA1RD_0RF1RE_0LB1LG_1LG0RC_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1RA1LD_0LF1LE_0RB1RG_1RG0LC_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12973_02 : ~halts (TM_from_str "1RB---_1LC1LF_1RD0LB_1RA0LE_0LG1LA_0LD0RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LD0RB_1LA0RE_0RG1RA_0RD0LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12973_03 : ~halts (TM_from_str "1RB---_1LC1LF_1RE0LD_1LC1RF_0LD0RA_0RG1RG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12973_04 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12973_05 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12973_06 : ~halts (TM_from_str "1RB---_1LC1LG_0LD0RD_1RF1LE_0LF1LA_0RB0LC_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RD0LD_1LF1RE_0RF1RA_0LB0RC_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12973_07 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LB_1RE1LD_1LF0RD_0LA1LB_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0LD0RB_1LE1RD_1RF0LD_0RA1RB_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12973_08 : ~halts (TM_from_str "1RB---_1LC1LG_0RD0LC_0LE0RA_0LF0RC_1RG0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12973_09 : ~halts (TM_from_str "1RB---_1LC1LG_0RF0LD_1LE1RG_1RF0LD_0LD0RA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12973_10 : ~halts (TM_from_str "1RB---_1LC1LG_1RD0LB_1LF0RE_1RD1LC_1LA1LB_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LD0RB_1RF0LE_1LD1RC_1RA1RB_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12973_11 : ~halts (TM_from_str "1RB---_1LC1RC_0RF0LD_1LE0LG_1RF1LG_1RB1RA_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12973_12 : ~halts (TM_from_str "1RB---_1LC1RC_0RF1LD_0LE1LG_1LA1LB_1RB0LC_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LC_0LF1RD_0RE1RG_1RA1RB_1LB0RC_0RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12973_13 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RB1RC_1RG1LF_0LG0RB_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_0LB1LC_1LG1RF_0RG0LB_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12973_14 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_0RG0LE_1RF0LF_0RB1RC_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
