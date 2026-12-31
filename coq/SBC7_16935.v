(* SBC7_16935.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16935) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16935_00 : ~halts (TM_from_str "1RB1RE_0LC1LD_0LE0RD_1LC0RA_1RF0LF_1RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_16935_01 : ~halts (TM_from_str "1RB1RE_0LC1LD_0RA1LB_0LF0LE_1RC0LG_---0LE_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_0LA1RB_0RF0RE_1LC0RG_---0RE_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [1] [0] [1;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16935_02 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RD1LB_0RA0LG_0RF0LD_1RC0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_16935_03 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RE1LA_0LB1LD_0RF1LG_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1LE1RA_0RB1RD_0LF1RG_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16935_04 : ~halts (TM_from_str "1RB1RE_0LC1LE_0LE0RD_1RE---_1LF0RG_1RC1LA_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16935_05 : ~halts (TM_from_str "1RB1RE_0LC1LE_0LE0RD_1RE---_1LF0RG_1RC1LA_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16935_06 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LA0RD_1RE---_1LF0RG_1RC1LA_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16935_07 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RE1LF_1LC0RA_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LE1RF_1RC0LA_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16935_08 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RE1LF_1LC0RA_0LC0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LE1RF_1RC0LA_0RC0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16935_09 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LF0LD_0RE---_1LC0RA_1LG1LB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RF0RD_0LE---_1RC0LA_1RG1RB_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16935_10 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LF0LD_0RE---_1LC0RA_1LG1LB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RF0RD_0LE---_1RC0LA_1RG1RB_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16935_11 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LF0LD_0RE---_1LC0RA_1LG1LB_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RF0RD_0LE---_1RC0LA_1RG1RB_1RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16935_12 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LF0LD_0RE---_1LC0RA_1LG1LB_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1RF0RD_0LE---_1RC0LA_1RG1RB_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16935_13 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RA0LD_0RB1LB_0RA0RF_1LB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B B [0] [1] [1;0;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16935_14 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
