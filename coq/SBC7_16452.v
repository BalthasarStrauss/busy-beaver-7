(* SBC7_16452.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16452) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16452_00 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0RF_0LE0RG_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_16452_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RC_1LE1RG_0LA0RF_0LC1LE_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [1;1;0] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=010110 d1a=11 *)
Lemma sbc7_16452_02 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1RE1RA_0LA0RF_0LE0LC_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;0;0] [0] [0;1;1;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16452_03 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LB_0LA0RE_1RG1RD_0LD0LB_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RB_0RA0LE_1LG1LD_0RD0RB_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16452_04 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_0LA0LE_0RA1LE_1LG0RD_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_0RA0RE_0LA1RE_1RG0LD_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G E [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16452_05 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_0LA0LE_0RA1LF_1LG0RD_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_0RA0RE_0LA1RF_1RG0LD_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16452_06 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_0LA0LE_0RA1RD_1LG0RD_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_0RA0RE_0LA1LD_1RG0LD_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16452_07 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_0LA1RE_0RC0LD_0LE0RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_0RA1LE_0LC0RD_0RE0LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16452_08 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LB0LE_0LG1LC_1LG1RE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RB0RE_0RG1RC_1RG1LE_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16452_09 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_---0RC_0LA0RE_0LG0LB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_---0LC_0RA0LE_0RG0RB_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16452_10 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0LA0RC_0LA0RE_0LG0LB_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0RA0LC_0RA0LE_0RG0RB_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16452_11 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0LA0RC_0LA0RE_0LG0LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0RA0LC_0RA0LE_0RG0RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16452_12 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0LA0RC_0LA0RE_0LG0LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0RA0LC_0RA0LE_0RG0RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16452_13 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0LB0RC_0LA0RE_0LG0LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0RB0LC_0RA0LE_0RG0RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16452_14 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_0RB0RC_0LA0RE_0LG0LD_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_0LB0LC_0RA0LE_0RG0RD_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
