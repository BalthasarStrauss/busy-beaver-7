(* SBC7_13052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13052_00 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RF0LD_1LA---_0LE0RF_1RG1LE_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LF0RD_1RA---_0RE0LF_1LG1RE_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13052_01 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RG0LD_1LA---_0LF0LD_1LE0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LG0RD_1RA---_0RF0RD_1RE0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13052_02 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RB0LD_1LC1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13052_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA---_0LF0LD_1LE0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA---_0RF0RD_1RE0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13052_04 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE0LD_1LA---_1LF1LA_1LG0RG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE0RD_1RA---_1RF1RA_1RG0LG_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13052_05 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE1LD_1LB0RB_0RD0LF_---1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE1RD_1RB0LB_0LD0RF_---1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13052_06 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RE1LD_1LB1LF_0RD0LA_0RG---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LE1RD_1RB1RF_0LD0RA_0LG---_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13052_07 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RG1LD_1RE0RG_1LC0LF_0LD1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_0LG1RD_1LE0LG_1RC0RF_0RD1RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13052_08 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RG0RD_0LE0RG_0LF0RD_1LA---_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LG0LD_0RE0LG_0RF0LD_1RA---_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13052_09 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RG1LD_0LE---_1RD1LF_1LB0RB_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LG1RD_0RE---_1LD1RF_1RB0LB_0LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13052_10 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_0LE0LG_0RF1LC_0LA0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_0RE0RG_0LF1RC_0RA0LG_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13052_11 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE0LC_0RG1LF_0LA0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13052_12 : ~halts (TM_from_str "1RB0LB_0RC---_1LD1RE_0LE1RG_0RF1LD_0LG0RB_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13052_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD0LE_0LA0RE_0RF---_1LE1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13052_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1LE_0LA0RE_0RF---_0LD1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
