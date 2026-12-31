(* SBC7_19205.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19205) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19205_00 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RE_0LE1LF_1RB0LB_0LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19205_01 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RE_0LE1RG_1RB0LB_0LC---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19205_02 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RG_0LE0RB_1RB1LA_0LC---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19205_03 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD0LE_0LE0RA_1LC1LE_0RD1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19205_04 : ~halts (TM_from_str "1RB0RG_0RC0RF_1RD1RD_1LE1RA_0LF1LE_1RC0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19205_05 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD---_1LE1RD_1RF0LD_0LE1RA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19205_06 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD---_1RE0LF_0LD1RA_1LD1RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19205_07 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD1RF_1LE0RA_0LA1LE_0LD1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LG_0RD1LF_1RE0LA_0RA1RE_0RD1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19205_08 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD1RF_1LE0RA_0LA1LE_0RG1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LG_0RD1LF_1RE0LA_0RA1RE_0LG1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19205_09 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD1RF_1LE0RA_0LA1LE_1LF1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LG_0RD1LF_1RE0LA_0RA1RE_1RF1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19205_10 : ~halts (TM_from_str "1RB0RG_0RC0RG_0LD1RF_1LE0RA_0LA1LE_1RE1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LG_0RD1LF_1RE0LA_0RA1RE_1LE1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19205_11 : ~halts (TM_from_str "1RB0RG_0RC0RG_0RD---_0LE1RA_1RD0LF_1LE1RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19205_12 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD1RE_0LE---_1RF0LB_0RC1LA_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19205_13 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0RD_0LE0LF_1RB1LC_0RA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19205_14 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0RD_0LE0LF_1RB1LC_0RE---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
