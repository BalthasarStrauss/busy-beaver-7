(* SBC7_15343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_00 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1LE_0LE0RE_1RB1LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1RE_0RE0LE_1LB1RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15343_01 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RB_0LE0RA_1RG1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LB_0RE0LA_1LG1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_02 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RB_0LE0RE_1RG1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD1LB_0RE0LE_1LG1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_15343_03 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_0RE0LB_1RG1LF_0LA---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15343_04 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0LF_1LE1RB_1LA0LE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RD_1LD0RF_1RE1LB_1RA0RE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_05 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_06 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_07 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_09 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_0LA0RF_1LB---_0RG0LA_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_0LA0RF_1LB---_0RG0LC_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_0LA0RF_1LB---_0RG0LD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_12 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_0LA0RF_1LB---_0RG0LE_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_13 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_0LA0RF_1LB---_0RG0LF_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15343_14 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RE_0LA0RF_1LF---_0RG0LD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
