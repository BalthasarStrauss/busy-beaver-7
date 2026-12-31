(* SBC7_14152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_00 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RF_0RE0LA_1LF1LB_0LG0LB_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LF_0LE0RA_1RF1RB_0RG0RB_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14152_01 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RF_1RE1RA_1LD0LF_0RC1LG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_02 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_03 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LE_0RE0LA_1LF1LG_0LC0LB_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RE_0LE0RA_1RF1RG_0RC0RB_0LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_04 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LG_0RE0LA_1LF0RF_0LC0LB_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RG_0LE0RA_1RF0LF_0RC0RB_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_05 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RF_1RE0LF_0LA0RB_0RE1LG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RF_1RE1RE_0LA0RB_0RE1LG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RF_1RE1RG_0LF0LB_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_08 : ~halts (TM_from_str "1RB0LF_0RC0LA_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14152_09 : ~halts (TM_from_str "1RB0LF_0RC0LA_0LD1RF_1LE0RB_0LA1RB_0RD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14152_10 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LB_0LG0RA_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RB_0RG0LA_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14152_11 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LB_0LG0RC_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RB_0RG0LC_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14152_12 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LA_1RE---_1LA1LC_0LG0RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0RA_1LE---_1RA1RC_0RG0LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010100 d1a=- *)
Lemma sbc7_14152_13 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0LG_1LE0RA_1LA1RE_1LC0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [1] [0] [1;0;0] [0] [0;1;1;1;0;0] [0;1;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14152_14 : ~halts (TM_from_str "1RB0LF_0RC0LA_0RD0RB_1LD0LE_0RF---_1LG0LE_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RA_0LD0LB_1RD0RE_0LF---_1RG0RE_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [0;1] [0] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
