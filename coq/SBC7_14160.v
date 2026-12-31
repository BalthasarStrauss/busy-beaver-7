(* SBC7_14160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14160_00 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1LE_0LE0RA_1RB1RC_1LG---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1RD1RE_0RE0LA_1LB1LC_1RG---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14160_01 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RA_0LE0RG_1RB0LF_0RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14160_02 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LD1RA_1RE0RG_---1LA_1RB1RC_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14160_03 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD---_1RE1LF_0LA0RC_0LG1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD---_1LE1RF_0RA0LC_0RG1LG_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14160_04 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1RG_1LE0LA_0LA0RB_0RD1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14160_05 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1RG_1LE1LE_0LA0RB_0RC1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14160_06 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1RG_1LE1RD_0LA0RB_0RC1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14160_07 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD1RG_1LE1RD_0LA0RB_0RD1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14160_08 : ~halts (TM_from_str "1RB0LF_0RC0LE_0LD1LA_1RE0LG_1LA0RF_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_0RD1RA_1LE0RG_1RA0LF_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14160_09 : ~halts (TM_from_str "1RB0LF_0RC0LE_0LD1LF_1RE0LG_1LA0RA_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_0RD1RF_1LE0RG_1RA0LA_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14160_10 : ~halts (TM_from_str "1RB0LF_0RC0LE_0LD1LF_1RE0LG_1LA0RF_1RB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_0RD1RF_1LE0RG_1RA0LF_1LB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14160_11 : ~halts (TM_from_str "1RB0LF_0RC0LE_0LD1RF_1LE0RB_0LA0LA_0RD1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14160_12 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LA_1LD1LB_1LG1LF_---0RB_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RE_0LD0RA_1RD1RB_1RG1RF_---0LB_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14160_13 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LE_1RE0RC_1LA1RB_1LB0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14160_14 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD0LE_1RE0RC_1LA1RB_1LB0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.
