(* SBC7_13374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13374_00 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LA1RC_1RE1RD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13374_01 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LD---_1LE0LB_1RF0RB_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13374_02 : ~halts (TM_from_str "1RB0LC_0LA1LD_1RD0LD_0RE0RG_1RF---_0LD0RA_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13374_03 : ~halts (TM_from_str "1RB0LC_0LA1LD_1RD0RG_0RE0LF_0RF0RD_1LB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13374_04 : ~halts (TM_from_str "1RB0LC_0LA1LD_1RD1LB_0RE---_0RF0RG_1LB1RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13374_05 : ~halts (TM_from_str "1RB0LC_0LA1LD_1RD1LG_0RE0LD_0RF0LB_1LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_1LD1RG_0LE0RD_0LF0RB_1RB0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A F [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13374_06 : ~halts (TM_from_str "1RB0LC_0LA1LD_1RD1LG_0RE0RF_0RF0LB_1LB0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RD_1LD1RG_0LE0LF_0LF0RB_1RB0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A F [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13374_07 : ~halts (TM_from_str "1RB0LC_0LA1LE_1RD1LB_0RE---_0RF0RD_1LB1RG_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13374_08 : ~halts (TM_from_str "1RB0LC_0LA1LE_1RD1LB_1RA0LE_0RF0LG_0RD1RE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13374_09 : ~halts (TM_from_str "1RB0LC_0LA1LE_1RD1LB_1RA0LE_0RF0RG_0RD1RF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13374_10 : ~halts (TM_from_str "1RB0LC_0LA1LF_0LD1RF_1RE0RF_1RA0LE_1LA1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13374_11 : ~halts (TM_from_str "1RB0LC_0LA1LF_0RD0RG_1RE1RC_1LB1LC_1RC---_0LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C E [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13374_12 : ~halts (TM_from_str "1RB0LC_0LA1LG_1LD0RE_1LE0LB_1RF0LC_1LA0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_1RD0LE_1RE0RB_1LF0RC_1RA0LF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13374_13 : ~halts (TM_from_str "1RB0LC_0LA1LG_1LD0RE_1LE0LB_1RF0LC_1LA0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_1RD0LE_1RE0RB_1LF0RC_1RA0LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13374_14 : ~halts (TM_from_str "1RB0LC_0LA1LG_1LD1RE_1RC0LB_0RF---_1LA1RF_1RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_1RD1LE_1LC0RB_0LF---_1RA1LF_1LF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
