(* SBC7_12594.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12594) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=100001 d1a=- *)
Lemma sbc7_12594_00 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD0RF_1RE0LA_0RA0RC_0RG---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [0] [0] [0;0;1] [0] [1;1;0;0;0;1] [1;0;0;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12594_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RE---_0RA0RF_0LG0RG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LC_0RE1LA_0LB1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1RG_0RE0LG_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_04 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LE_1RE0LB_1RF---_1LB1RF_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD1RE_1LE0RB_1LF---_1RB1LF_0LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_05 : ~halts (TM_from_str "1RB0LC_1LC0LF_0LE1RD_0RB0LA_1RD1LB_0RG---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RF_0RE1LD_0LB0RA_1LD1RB_0LG---_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1RD_1LF0RB_0RF1LE_1RD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RE1LD_1RF0LB_0LF1RE_1LD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12594_07 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LA_1RB1RA_0RA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE0RA_1LB1LA_0LA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12594_08 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE1LA_1RB1RA_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LB_0RF1RD_1RE1RA_1LB1LA_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12594_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0RA_1RE0RB_0LF1LA_1RD1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0LA_1LE0LB_0RF1RA_1LD1LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_0RE0RA_---0LF_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_11 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LE0RB_0LE0RD_1RA1LF_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RD_0RE0LB_0RE0LD_1LA1RF_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_12 : ~halts (TM_from_str "1RB0LC_1LC1LE_0LD0LD_1RA1LG_1LF0RE_0RC---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0RD0RD_1LA1RG_1RF0LE_0LC---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12594_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1RD_0RB1LA_1RC0LF_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1LD_0LB1RA_1LC0RF_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12594_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LF1LD_1LE---_1LC0RE_1RG0RB_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RF1RD_1RE---_1RC0LE_1LG0LB_1RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
