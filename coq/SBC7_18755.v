(* SBC7_18755.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18755) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18755_00 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RA_1RE1LD_1RF1LA_1LD1LB_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LA_1LE1RD_1LF1RA_1RD1RB_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18755_01 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RB_1LE0LA_0RF0LA_1RD1RF_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18755_02 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RB_1RE0LA_0RF---_1LC1RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18755_03 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RB_1RE0LG_0RF1LC_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18755_04 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RD_1RE0LG_0RF0LE_1LC1RA_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18755_05 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RF_1RE0LA_1LC1RA_1RG0LF_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18755_06 : ~halts (TM_from_str "1RB0LG_0RC---_0LD0RG_1RE1LF_0RF0LA_1LG1LB_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD0LG_1LE1RF_0LF0RA_1RG1RB_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18755_07 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RE_1RE1LF_0RF0LA_1LC0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0RD1LE_1LE1RF_0LF0RA_1RC0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18755_08 : ~halts (TM_from_str "1RB0LG_0RC---_0LD1RF_1LE1RD_1RC0LD_1RG1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18755_09 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0LF_0LE1RG_1RF0LE_1LA0RB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18755_10 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_0LE1RF_1LD0LA_0RD0RG_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18755_11 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_0LE1RF_1LD0LA_0RD1RB_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18755_12 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_0LE1RF_1LD0LA_0RD1RB_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18755_13 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_0LE1RF_1LD0LA_0RD1RB_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18755_14 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_0LE1RF_1LD0LA_0RD1RB_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.
