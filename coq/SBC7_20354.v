(* SBC7_20354.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20354) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20354_00 : ~halts (TM_from_str "1RB1RG_0LC1LF_0RA1LD_0LE0RA_1LB---_1LG1RA_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20354_01 : ~halts (TM_from_str "1RB1RG_0LC1LF_0RA1LD_0LE0RA_1LB---_1RC1RA_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20354_02 : ~halts (TM_from_str "1RB1RG_0LC1LF_1LE1LD_1LE---_1RF1LB_0RF0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_1RE1RD_1RE---_1LF1RB_0LF0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20354_03 : ~halts (TM_from_str "1RB1RG_0LC1LF_1LE1LD_1LE---_1RF1LB_0RG0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_1RE1RD_1RE---_1LF1RB_0LG0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20354_04 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RA1RD_0RE0RA_1LA1RE_1LE0LB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20354_05 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RE1LD_1LB0RB_0RD0LB_0RA---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RF_1LE1RD_1RB0LB_0LD0RB_0LA---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20354_06 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_0RF0RE_1LB0RF_1LA1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20354_07 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_0RF0RE_1LB1RB_1LA0LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20354_08 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_0RF0RE_1LB1RB_1LA1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20354_09 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_0RF0RE_1LB1RB_1LD1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20354_10 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_1RF0RE_1LB1RB_1LE1LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20354_11 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_1RF0RE_1LB1RB_1LE1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20354_12 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_1RF0RE_1LB1RB_1RA1LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20354_13 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_1RF0RE_1LB1RB_1RA1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20354_14 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_1RF0RE_1LB1RF_1RA0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
