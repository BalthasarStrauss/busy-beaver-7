(* SBC7_19850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19850_00 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LB0LD_1RE0LA_0RF---_0RB0RE_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19850_01 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LB0LD_1RE0LA_0RF0RC_0RB0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19850_02 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RF_1RE0LC_1LE0LA_1LC0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LF_1LE0RC_1RE0RA_1RC0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19850_03 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0LA_0LD1LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0RA_0RD1RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001110 d1=001111 d1a=- *)
Lemma sbc7_19850_04 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1LD_1RE0RF_0LA0RG_1RD0LC_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD1RD_1LE0LF_0RA0LG_1LD0RC_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D D [1] [0] [0;1;1] [0] [0;0;1;1;1;0] [0;0;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19850_05 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RE_1LC0RB_0RG0LA_0LA1LD_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19850_06 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LF_1RE1LD_1LA0RF_1LG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RF_1LE1RD_1RA0LF_1RG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_19850_07 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LG_1LE0RG_1RF1RB_0LG0RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RG_1RE0LG_1LF1LB_0RG0LE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19850_08 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RD_1LE0RG_1RE0RF_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0LD_1RE0LG_1LE0LF_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19850_09 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RC_1LE1LB_0LA0LB_0LG1LE_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LC_1RE1RB_0RA0RB_0RG1RE_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19850_10 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RC_1LE1LB_0LA0RG_1RA0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LC_1RE1RB_0RA0LG_1LA0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19850_11 : ~halts (TM_from_str "1RB1LF_0RC---_0RD1RC_1LE1RC_0LA0RF_0LG1LE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD1LC_1RE1LC_0RA0LF_0RG1RE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19850_12 : ~halts (TM_from_str "1RB1LF_0RC---_1LB0RD_1LE0RG_1RE0RF_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RB0LD_1RE0LG_1LE0LF_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19850_13 : ~halts (TM_from_str "1RB1LF_0RC---_1LC1RD_0RG1RE_0LA1RF_0LA0LE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19850_14 : ~halts (TM_from_str "1RB1LF_0RC---_1LD0RD_1LE0RG_1LF1LF_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_1RD0LD_1RE0LG_1RF1RF_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.
