(* SBC7_16584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16584_00 : ~halts (TM_from_str "1RB1RA_0LC1LG_0RF1RD_0RE---_1LF1RC_0LA0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16584_01 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RC_0LC0LB_0RA---_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LC_0RC0RB_0LA---_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16584_02 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RC_0LC0LB_0RA---_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LC_0RC0RB_0LA---_0LD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16584_03 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RC_0LC0LB_0RA1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LC_0RC0RB_0LA1RD_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16584_04 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RC_0RF0LB_0RA1LB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LC_0LF0RB_0LA1RB_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16584_05 : ~halts (TM_from_str "1RB1RA_0LC1LG_1RF0LD_1LE0RG_0LC0LB_0RA---_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC1RG_1LF0RD_1RE0LG_0RC0RB_0LA---_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16584_06 : ~halts (TM_from_str "1RB1RA_0LC1RD_0RD0LB_1LE0RE_1RA1LF_1RF0RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A B [0] [1] [1;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16584_07 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LA0LD_1RE1LC_1RC---_0RG0LG_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16584_08 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LE1LD_0LC0RB_0RA1RF_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16584_09 : ~halts (TM_from_str "1RB1RA_0LC1RF_1LE1LD_0LC0RB_0RA1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16584_10 : ~halts (TM_from_str "1RB1RA_0LC1RG_1LF1LD_0LE0RB_1LB0RD_0RA---_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_16584_11 : ~halts (TM_from_str "1RB1RA_0RC---_0LD1RD_1RE0LF_1LD0RA_1LB0LG_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0RD1LD_1LE0RF_1RD0LA_1RB0RG_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [1;0;1] [0] [0;1;0;0;1;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_16584_12 : ~halts (TM_from_str "1RB1RA_0RC---_0LD1RD_1RE0LF_1LD0RA_1RD0LG_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_0RD1LD_1LE0RF_1RD0LA_1LD0RG_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [1;0;1] [0] [0;1;0;0;1;0] [1;1;0;0;1;0] [1;0;1;1;0;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16584_13 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0LD_1RB0LF_1RA0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0RD_1LB0RF_1LA0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F D [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16584_14 : ~halts (TM_from_str "1RB1RA_0RC---_1LD1RA_0LE0LD_1RB0LF_1RE0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC---_1RD1LA_0RE0RD_1LB0RF_1LE0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F D [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;0;1;0] 15000%N. Qed.
