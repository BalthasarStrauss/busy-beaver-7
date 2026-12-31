(* SBC7_13484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101100 d1=101111 d1a=1 *)
Lemma sbc7_13484_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LG_0RE0LA_0RA0LF_1RA---_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E G [0] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;1;1] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13484_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0RG_1LE1RD_1LB1LF_1LE0LE_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0LG_1RE1LD_1RB1RF_1RE0RE_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_13484_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LD_1LE0LF_---0RF_1LB1LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RD_1RE0RF_---0LF_1RB1RG_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13484_03 : ~halts (TM_from_str "1RB0LC_1LA1LA_0LD1LC_1RD1RE_1RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13484_04 : ~halts (TM_from_str "1RB0LC_1LA1LA_0RD0LG_1LE0RE_0LF0RE_1RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_0LD0RG_1RE0LE_0RF0LE_1LC0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13484_05 : ~halts (TM_from_str "1RB0LC_1LA1LA_0RD0LG_1LE0RE_0LF0RE_1RC1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_0LD0RG_1RE0LE_0RF0LE_1LC1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13484_06 : ~halts (TM_from_str "1RB0LC_1LA1LA_0RD0LG_1LE0RE_0LF0RE_1RC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_0LD0RG_1RE0LE_0RF0LE_1LC1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13484_07 : ~halts (TM_from_str "1RB0LC_1LA1LA_0RD0LG_1LE0RE_0LF1LC_1RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_0LD0RG_1RE0LE_0RF1RC_1LC0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13484_08 : ~halts (TM_from_str "1RB0LC_1LA1LA_0RD0LG_1LE0RE_0LF1LC_1RC1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_0LD0RG_1RE0LE_0RF1RC_1LC1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13484_09 : ~halts (TM_from_str "1RB0LC_1LA1LA_0RD0LG_1LE0RE_0LF1LC_1RC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_0LD0RG_1RE0LE_0RF1RC_1LC1LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13484_10 : ~halts (TM_from_str "1RB0LC_1LA1LA_0RD0LG_1LE0RE_0LF1RC_1RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_0LD0RG_1RE0LE_0RF1LC_1LC0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13484_11 : ~halts (TM_from_str "1RB0LC_1LA1LA_1LD0LG_1RE1LA_0RF0RE_1LG1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RA_1RD0RG_1LE1RA_0LF0LE_1RG1LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13484_12 : ~halts (TM_from_str "1RB0LC_1LA1LA_1LD1RF_1RE0RG_1RC0RE_0RA0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13484_13 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13484_14 : ~halts (TM_from_str "1RB0LC_1LA1LC_0LD1LF_0RE0LB_1LF---_1RG1RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_0RD1RF_0LE0RB_1RF---_1LG1LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
