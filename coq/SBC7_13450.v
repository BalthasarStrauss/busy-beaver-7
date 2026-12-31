(* SBC7_13450.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13450) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13450_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_0LG1RF_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_0RG1LF_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13450_01 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_0LG1RF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_0RG1LF_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13450_02 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_0LG1RF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_0RG1LF_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13450_03 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_0RG0RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_0LG0LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13450_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_1LG0RF_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_1RG0LF_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13450_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_0RF---_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_0LF---_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13450_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_1LF---_0LG1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_1RF---_0RG1LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13450_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LE_0LA1RE_1LF---_0RG1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RE_0RA1LE_1RF---_0LG1LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13450_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0LF0RA_0RA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0RF0LA_0LA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13450_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0LF0RA_1LD1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0RF0LA_1RD1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13450_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF---_1RB0RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF---_1LB0LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13450_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0RA_1RB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0LA_1LB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13450_12 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD---_0RB1LG_0LD1RF_0RG0LA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0RD---_0LB1RG_0RD1LF_0LG0RA_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=00110 d1=01110 d1a=01 *)
Lemma sbc7_13450_13 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD1LG_1LB0LD_1RB1LF_1RG---_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0RD1RG_1RB0RD_1LB1RF_1LG---_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D E [0] [0] [0;0;1] [0] [0;0;1;1;0] [0;1;1;1;0] [0;0;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13450_14 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD1RF_1RC1LB_0LF0RD_0RG0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_0RD1LF_1LC1RB_0RF0LD_0LG0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.
