(* SBC7_16580.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16580) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16580_00 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16580_01 : ~halts (TM_from_str "1RB1RA_0LC---_1RD0RC_1LD0LE_0LF1RF_1RG0LG_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16580_02 : ~halts (TM_from_str "1RB1RA_0LC---_1RE1LD_0LE0RF_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1LE1RD_0RE0LF_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16580_03 : ~halts (TM_from_str "1RB1RA_0LC---_1RF0LD_0LE0RC_1LF0LE_1RG0LC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1LF0RD_0RE0LC_1RF0RE_1LG0RC_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16580_04 : ~halts (TM_from_str "1RB1RA_0LC---_1RF0LD_0LE0RC_1LF1LD_1RG0LC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1LF0RD_0RE0LC_1RF1RD_1LG0RC_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16580_05 : ~halts (TM_from_str "1RB1RA_0LC---_1RF1RD_1LE1RG_0LC0RF_0RD0LD_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16580_06 : ~halts (TM_from_str "1RB1RA_0LC---_1RG1LD_0LE0RF_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC---_1LG1RD_0RE0LF_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16580_07 : ~halts (TM_from_str "1RB1RA_0LC0LA_0LD0RB_1RE1LB_0RF---_1RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16580_08 : ~halts (TM_from_str "1RB1RA_0LC0LE_1LD0RC_1LE---_1LF0RG_1RA1RD_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_16580_09 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RE1LD_1RD0LE_0RA1LF_0LC1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LE1RD_1LD0RE_0LA1RF_0RC1RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_16580_10 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RE1LD_1RD0LE_0RA1LF_0RF1LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LE1RD_1LD0RE_0LA1RF_0LF1RB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16580_11 : ~halts (TM_from_str "1RB1RA_0LC0LG_1RF1LD_0LE0LF_1LC1LB_1LC0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0RG_1LF1RD_0RE0RF_1RC1RB_1RC0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16580_12 : ~halts (TM_from_str "1RB1RA_0LC0RC_1LE0RD_1LB0RG_1LF0LC_1RA1RD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16580_13 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RF0LD_1LE1LG_0LC1LB_0RA---_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LC_1LF0RD_1RE1RG_0RC1RB_0LA---_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16580_14 : ~halts (TM_from_str "1RB1RA_0LC0RD_0LE0LD_1LC0RG_1LF0RD_1RA---_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
