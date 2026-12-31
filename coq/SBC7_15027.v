(* SBC7_15027.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15027) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15027_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE---_1LB1LF_0LG1LA_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE---_1RB1RF_0RG1RA_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=01111 d1a=01 *)
Lemma sbc7_15027_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE0LF_1LC1RA_1LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE0RF_1RC1LA_1RG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1] [0] [0;1;1;0;1] [0;1;1;1;1] [1;0;0;1;1] [0;1] [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15027_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE0LG_1LB1LF_0LD1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE0RG_1RB1RF_0RD1RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15027_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE0LG_1LB1LF_0LD1LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE0RG_1RB1RF_0RD1RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15027_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE0RA_1LA0LG_1RB0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE0LA_1RA0RG_1LB0RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_15027_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_1LE1LG_1LB1LF_0LD1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_1RE1RG_1RB1RF_0RD1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_15027_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RF0LD_0LE1RG_1LC0RB_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15027_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RF1LD_1LE---_1RB0LB_0RG1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LF1RD_1RE---_1LB0RB_0LG1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15027_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RG0LD_1LE0RF_1LA0LG_1RB0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LG0RD_1RE0LF_1RA0RG_1LB0RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15027_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RG0LD_1LE1LE_1LA0LG_1RB0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LG0RD_1RE1RE_1RA0RG_1LB0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15027_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RG0LD_1LE1LE_1LA0LG_1RB0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LG0RD_1RE1RE_1RA0RG_1LB0RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_15027_11 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RE0LD_1RA0LG_---1RF_0RD0LE_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_15027_12 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RE0LD_1RA0LG_---1RF_0RD0LE_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D F [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15027_13 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE0LD_1LC0RF_1RF1RD_1RG---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15027_14 : ~halts (TM_from_str "1RB0RF_1LC0RC_0LE1RD_0RC1LB_0RF0LG_1LG0LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_0RE1LD_0LC1RB_0LF0RG_1RG0RB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
