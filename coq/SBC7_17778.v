(* SBC7_17778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17778_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE0RF_1RA1LF_0LA1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE0LF_1LA1RF_0RA1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17778_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE0RG_1RA1RF_0LB---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE0LG_1LA1LF_0RB---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17778_02 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RA_1LE1LE_0LA0LF_1LC0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LA_1RE1RE_0RA0RF_1RC0RG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17778_03 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1LG_1LE1RF_1RG1LF_0LE0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1RG_1RE1LF_1LG1RF_0RE0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17778_04 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE---_0RA1LF_0LG0LA_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE---_0LA1RF_0RG0RA_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17778_05 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RB_0LE1LF_---1RC_1LG0LA_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LB_0RE1RF_---1LC_1RG0RA_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17778_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RG_---0LE_1RG1LF_0LE0LA_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LG_---0RE_1LG1RF_0RE0RA_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17778_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_1RB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_1LB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17778_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_1RB0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_1LB0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17778_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_1RA1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_1LA1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17778_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1LG1LF_0LA0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1RG1RF_0RA0LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17778_11 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17778_12 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RG_1RA1LF_0LA1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LG_1LA1RF_0RA1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17778_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LC1LD_1LA0LG_0LF1RE_---0RA_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RC1RD_1RA0RG_0RF1LE_---0LA_0LD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17778_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_0LE0LG_0RA1LF_0LA0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_0RE0RG_0LA1RF_0RA0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
