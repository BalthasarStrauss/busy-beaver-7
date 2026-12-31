(* SBC7_14483.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14483) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14483_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1LE0LE_1RA1LF_0LB1LG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14483_01 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1LE0RA_1RD1LF_1RE0LB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14483_02 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD---_1LE1LF_1RA1LF_1RD0LB_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14483_03 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LA_1LE0LD_1RA0LF_0LB0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_0RD0RA_1RE0RD_1LA0RF_0RB0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14483_04 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0LB_1LE1RB_1RA0RF_---1LG_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14483_05 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LC0LD_1RB0LE_1LF1RC_1LG---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RC0RD_1LB0RE_1RF1LC_1RG---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_14483_06 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1LF_1LE---_0RG0LA_0LB1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1RF_1RE---_0LG0RA_0RB1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_14483_07 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1LF_1LE---_1RB0LA_0LB1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1RF_1RE---_1LB0RA_0RB1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14483_08 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RE_0LE1RA_1RB0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14483_09 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LB_0LE---_1RC0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14483_10 : ~halts (TM_from_str "1RB0RA_0RC1RG_1RD0LD_1LC1RE_0LF---_1RB1LF_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14483_11 : ~halts (TM_from_str "1RB0RA_1LB0LC_0LD0RF_1LE0LA_1RC1RD_1RG---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14483_12 : ~halts (TM_from_str "1RB0RA_1LB0LC_0LD1RD_1RE0LE_0RA0LF_0RG1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14483_13 : ~halts (TM_from_str "1RB0RA_1LB0LC_0LD1RD_1RE0LE_0RA0LF_0RG1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14483_14 : ~halts (TM_from_str "1RB0RA_1LB0LC_0LD1RD_1RE0LE_0RA0LF_0RG1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
