(* SBC7_16538.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16538) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16538_00 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD1RF_1LE0RE_1RB0LC_0LA0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD1LF_1RE0LE_1LB0RC_0RA0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_16538_01 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD0LD_1LF0RE_0RB1RA_1LC0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1LD0RD_1RF0LE_0LB1LA_1RC0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_16538_02 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD0LF_1RB0RE_1LF1RD_0LA0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1LD0RF_1LB0LE_1RF1LD_0RA0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16538_03 : ~halts (TM_from_str "1RB1LG_1LC---_0LA1RD_0LG0RE_0LF0RG_0RB0LB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0RA1LD_0RG0LE_0RF0LG_0LB0RB_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16538_04 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1LA0RC_1LB1LF_0LA0LB_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1RA0LC_1RB1RF_0RA0RB_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16538_05 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1RG0RC_1LB1LF_0LA0RC_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1LG0LC_1RB1RF_0RA0LC_1RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16538_06 : ~halts (TM_from_str "1RB1LG_1LC---_0RF1RD_0LA0RE_1RF0LB_0RG0LD_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LF1LD_0RA0LE_1LF0RB_0LG0RD_1RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16538_07 : ~halts (TM_from_str "1RB1LG_1LC---_1LF0RD_0RF0RE_1RC1RD_1RA0LB_1RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16538_08 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16538_09 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16538_10 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16538_11 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1RD_0RE0LD_1LB0RG_0RD0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16538_12 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LD0LB_1RE1LD_1RF0LF_1LB0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RA_0RD0RB_1LE1RD_1LF0RF_1RB0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16538_13 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16538_14 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
