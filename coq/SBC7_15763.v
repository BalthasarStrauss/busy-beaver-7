(* SBC7_15763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15763_00 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LA1LB_1RF0LA_0RC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15763_01 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LA1RB_0RF0LB_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15763_02 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LA1RE_0RF0LB_0LA0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15763_03 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LE---_0RF0LB_0LA0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15763_04 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LE---_0RF0LB_0LA0RB_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15763_05 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RE_0LE1RF_0RF0LB_0LA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15763_06 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RF_0LE---_1RB0LB_0RG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15763_07 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15763_08 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0RC_0LE0RA_1LC0LF_1LG---_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0LC_0RE0LA_1RC0RF_1RG---_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15763_09 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE0RA_0LF0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE0LA_0RF0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15763_10 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LD_0LE1RG_0LF0RA_1LA0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RD_0RE1LG_0RF0LA_1RA0RE_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15763_11 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RF0RD_0LE0LG_1LA0LF_0RD0RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB0LC_1LF0LD_0RE0RG_1RA0RF_0LD0LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15763_12 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA0RA_1RC1LE_0LC0LF_1LE0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RA0LA_1LC1RE_0RC0RF_1RE0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15763_13 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LA0RA_1RC1LE_0LC0LF_1LE0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RA0LA_1LC1RE_0RC0RF_1RE0RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A A E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15763_14 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC0LE_1LG0LF_---1LG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC0RE_1RG0RF_---1RG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
