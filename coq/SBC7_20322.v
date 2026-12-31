(* SBC7_20322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20322_00 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RE0LD_1LB1LG_0LC1RF_0LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RE_1LE0RD_1RB1RG_0RC1LF_0RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20322_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RG1LD_1LE0LC_1RF1LG_---0RA_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LG1RD_1RE0RC_1LF1RG_---0LA_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_20322_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE0LD_0LE---_1RF1LB_1LE0RG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE0RD_0RE---_1LF1RB_1RE0LG_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20322_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE0LD_0RB---_1RF1LG_1LC0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE0RD_0LB---_1LF1RG_1RC0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20322_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE0RD_---1RC_0LA1RE_1LB0LG_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE0LD_---1LC_0RA1LE_1RB0RG_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20322_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE0RD_---1RC_0LA1RE_1LG0LB_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE0LD_---1LC_0RA1LE_1RG0RB_1RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20322_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LD_1LE0RG_0RA0LB_0RC---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20322_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD0LD_1LE0RG_0RA0LB_0RC---_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20322_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RD1LD_0LE0RA_1LC1LB_1LG0RA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LD1RD_0RE0LA_1RC1RB_1RG0LA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_20322_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1LD_0LE0LG_1LC1LE_1RE0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1LF1RD_0RE0RG_1RC1RE_1LE0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20322_10 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LE0LD_1LE---_1RF1LB_0RF0RA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0RE0RD_1RE---_1LF1RB_0LF0LA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20322_11 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RA_1LB0LD_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LA_1RB0RD_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20322_12 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RA_1LB1LE_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LA_1RB1RE_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20322_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RA_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LA_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20322_14 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0RD_---1RC_0LA1RE_0LF1RG_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_1RE0LD_---1LC_0RA1LE_0RF1LG_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
