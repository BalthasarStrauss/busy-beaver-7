(* SBC7_18762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18762_00 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RG0LF_0LA1LD_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18762_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RE_1LE1RA_0RG0LF_0LA1RF_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18762_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_1RE1LF_0RF0LA_1LG1LB_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_1LE1RF_0LF0RA_1RG1RB_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18762_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18762_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18762_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RB_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18762_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_0RE1LG_1LF0RF_0LC0LB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_0LE1RG_1RF0LF_0RC0RB_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18762_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RC_1LE0RC_1RD1LF_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD1LC_1RE0LC_1LD1RF_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_18762_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE1RA_1RC0LF_0LA0LG_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_18762_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE1RA_1RC0LF_0LA0LG_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_18762_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE1RA_1RC0LF_0LA1LD_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_18762_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE1RA_1RC0LF_0LA1LD_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_18762_12 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE1RA_1RC0LF_0LA1RF_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_18762_13 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE1RA_1RC0LF_0LA1RF_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_18762_14 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RE_1LE1RA_1RC0LF_0LA1RF_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.
