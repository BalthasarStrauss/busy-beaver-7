(* SBC7_16297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16297_00 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LG_1LG0LA_0LF0LB_0RD0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1RG_1RG0RA_0RF0RB_0LD0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16297_01 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LG_1LG0LA_0LF1LB_0RD0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1RG_1RG0RA_0RF1RB_0LD0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16297_02 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1LG_1RA0LA_0LF0LB_0RD0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1RD1RG_1LA0RA_0RF0RB_0LD0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16297_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RD_1RF0LA_1LB1LC_0RG0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16297_04 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RG_1RF1LE_1RA0LC_1RC0RF_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_16297_05 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LF_1LE0RG_1RD1LF_1LC0LA_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=00 d1a=1 *)
Lemma sbc7_16297_06 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_1LE0RG_1LD0LA_1RE0LG_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C F [1] [1] [1] [1] [0;1] [0;0] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16297_07 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RG_1LE1RE_0RC0LF_0LA1LG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=101 *)
Lemma sbc7_16297_08 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1LG_0RE0LD_1LF0LD_0RC0LB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC---_1LD1RG_0LE0RD_1RF0RD_0LC0RB_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16297_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RA_1LC1RE_0RG0LF_0LA1RF_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16297_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD1RG_0LA1RG_0LF0LF_1LD0RB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16297_11 : ~halts (TM_from_str "1RB1LE_1RC0LA_0LD---_1RG1LE_1LC0LF_0RA0RG_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16297_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD---_1LE1RF_0LF1RB_0RG1RD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16297_13 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RA_0RE0LC_0LF0RC_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G B A [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_16297_14 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RA_0RE0RE_0LF0RC_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
