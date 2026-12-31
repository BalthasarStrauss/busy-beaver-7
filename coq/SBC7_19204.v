(* SBC7_19204.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19204) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19204_00 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD0RA_0LE1RC_0LF1LE_1RC0LC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19204_01 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD---_1LE1LD_1RA1LF_0LD1LA_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LE_0RD---_1RE1RD_1LA1RF_0RD1RA_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19204_02 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD---_1LE1LD_1RA1LF_0LD1LA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LE_0RD---_1RE1RD_1LA1RF_0RD1RA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D A [1] [1] [0] [1] [0;1;1;0] [1;0;1;0] [0;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19204_03 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD0LE_1LB0LG_1LF1LC_1RA0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19204_04 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LC_1LE1LE_1RF1RC_1RA1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_19204_05 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RD_0LE0LF_1RF0LC_1RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [1;0;0] [1] [1;0;1;0;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19204_06 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD1RD_1LE1RA_0LF1LE_1RC0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19204_07 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_1LE0RC_0LF0LD_1RA1RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19204_08 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD---_1LE0RC_0LF0LD_1RA1RD_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19204_09 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD1RA_0RE1LF_1LF0RA_0LA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_19204_10 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE0RA_0LF0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_19204_11 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE0RA_1RB0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_19204_12 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE0RE_1RB0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19204_13 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE1LC_1RB0LB_0LC---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19204_14 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RE_0LE0RA_1RB0LB_0LC---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
