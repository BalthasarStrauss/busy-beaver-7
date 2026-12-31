(* SBC7_19131.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19131) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19131_00 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LC_0RE1LF_0LB1RA_1RG0RD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19131_01 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LC_0RE1LG_0LB1RA_---0RD_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19131_02 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LC_0RE1LG_0LB1RA_---0RD_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19131_03 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LC_0RE1LG_0LB1RA_---0RD_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19131_04 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RD0LD_1LE1LB_0LC1RE_0RG1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1LD0RD_1RE1RB_0RC1LE_0LG1LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19131_05 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RD0RB_1RG1LE_1LF0RA_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_0LD0LB_1LG1RE_1RF0LA_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_19131_06 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD0RB_1LE1LG_1RA0RF_0RC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD0LB_1RE1RG_1LA0LF_0LC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B C [1] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_19131_07 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD0RB_1LE1LG_1RE0RF_0RC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD0LB_1RE1RG_1LE0LF_0LC1LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B C [1] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19131_08 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LA0RE_1RF1RC_---0RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_19131_09 : ~halts (TM_from_str "1RB0RF_1LC1LC_0LD0LD_1LE1LG_1RA0LC_0RE1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RC_0RD0RD_1RE1RG_1LA0RC_0LE1LF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [0;0] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_19131_10 : ~halts (TM_from_str "1RB0RF_1LC1LC_0RE1LD_1LE---_1LF0RA_0LG0LC_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RC_0LE1RD_1RE---_1RF0LA_0RG0RC_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19131_11 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LD1LD_1LE0LG_1RA0LC_1RF0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RC_1RD1RD_1RE0RG_1LA0RC_1LF0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19131_12 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RE1LD_0LC0RB_0RD0RA_0RG1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19131_13 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RE1LD_0LC0RB_0RD0RA_0RG1LD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19131_14 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE0LD_0LC0RD_1RA0LG_0RG---_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE0RD_0RC0LD_1LA0RG_0LG---_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
