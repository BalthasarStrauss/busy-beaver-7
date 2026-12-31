(* SBC7_15163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_15163_00 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RG1LD_0LF0LE_1RD1RE_0LC0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15163_01 : ~halts (TM_from_str "1RB0RG_1LC---_---0LD_1RE1RF_0RF1LA_0LA1RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15163_02 : ~halts (TM_from_str "1RB0RG_1LC---_0LA0LD_1RE1RC_0RF1LA_0LA1RD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15163_03 : ~halts (TM_from_str "1RB0RG_1LC---_0LA0LD_1RE1RC_0RF1LA_0LA1RD_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_15163_04 : ~halts (TM_from_str "1RB0RG_1LC---_0LA1LD_1LE1LC_1LF1RA_0RE0LD_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RA1RD_1RE1RC_1RF1LA_0LE0RD_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_15163_05 : ~halts (TM_from_str "1RB0RG_1LC---_0LE0LD_0RB0LB_1RF1LG_0RA1LF_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RE0RD_0LB0RB_1LF1RG_0LA1RF_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15163_06 : ~halts (TM_from_str "1RB0RG_1LC---_0RA0LD_1RE0LE_0RF0LG_0LA1RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_15163_07 : ~halts (TM_from_str "1RB0RG_1LC---_0RA1LD_1RC0LE_1LF1LG_0LD1LF_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LA1RD_1LC0RE_1RF1RG_0RD1RF_0LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15163_08 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1LD_1LE1RA_1LF1LG_1LC0LE_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LD1RD_1RE1LA_1RF1RG_1RC0RE_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15163_09 : ~halts (TM_from_str "1RB0RG_1LC---_0RF1LD_0LE0RA_1RC0LC_1LD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15163_10 : ~halts (TM_from_str "1RB0RG_1LC---_0RF1LD_0LE0RA_1RC0LG_1LD1RE_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_15163_11 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_0LE0LC_1RF0LA_0RA1LF_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD1RC_0RE0RC_1LF0RA_0LA1RF_1LD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [1] [0] [0;0;1] [0] [0;1;0;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15163_12 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_0RC0RF_1RA1RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15163_13 : ~halts (TM_from_str "1RB0RG_1LC---_1LF1LD_0LE0LF_0RF0LC_1RC1RA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RF1RD_0RE0RF_0LF0RC_1LC1LA_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15163_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LF1RD_1RG0LE_0RA1LF_0LD0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
