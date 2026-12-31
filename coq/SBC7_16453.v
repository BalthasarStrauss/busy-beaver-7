(* SBC7_16453.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16453) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16453_00 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0RC0RC_0LA0RE_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0LC0LC_0RA0LE_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16453_01 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0RC0RC_0LA0RE_0LG1LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0LC0LC_0RA0LE_0RG1RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16453_02 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_1LB0RC_0LA0RE_0LG1LD_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_1RB0LC_0RA0LE_0RG1RD_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16453_03 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_1LD0RC_0LA0RE_0LG0LB_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_1RD0LC_0RA0LE_0RG0RB_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16453_04 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_1LD0RC_0LA0RE_0LG1LB_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_1RD0LC_0RA0LE_0RG1RB_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16453_05 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_1LE0RC_0LA0RE_0LG0LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_1RE0LC_0RA0LE_0RG0RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16453_06 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LG_0RC0LE_0LA1LF_0LD1LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RG_0LC0RE_0RA1RF_0RD1RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16453_07 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16453_08 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LD_1LE0RG_0LA0LA_0RC1RF_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_16453_09 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RB_1LE0RA_0LF0LF_0RG0LA_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16453_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1LE1RF_0LF1RA_0RC0LG_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16453_11 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1LE1RF_0LF1RA_0RC0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16453_12 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1LE1RF_1RD1RA_0RC0LG_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16453_13 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RE_1LE1RF_1RD1RA_0RC0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100010 d1=000010 d1a=- *)
Lemma sbc7_16453_14 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RF_1LE0LE_0LA0RA_0LD0RG_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LF_1RE0RE_0RA0LA_0RD0LG_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [1] [0] [0] [0] [1;0;0;0;1;0] [0;0;0;0;1;0] [0;0;1;1;0;1] (@nil Sym) [1;0;0;0;1;0] 15000%N. Qed.
