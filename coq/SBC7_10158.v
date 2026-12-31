(* SBC7_10158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10158_00 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10158_01 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD1RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10158_02 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10158_03 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10158_04 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10158_05 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10158_06 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1RC_1RC1LB_1LD0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1LC_1LC1RB_1RD0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10158_07 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1RC_1RC1LB_1LD0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1LC_1LC1RB_1RD0LD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10158_08 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1RC_1RF1LB_1LD0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1LC_1LF1RB_1RD0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10158_09 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE1RC_1RF1LB_1LD0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE1LC_1LF1RB_1RD0LD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10158_10 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LD0RD_0RE0LF_1RC1LE_1LA---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_1RD0LD_0LE0RF_1LC1RE_1RA---_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10158_11 : ~halts (TM_from_str "1RB1LG_0LC1LA_1LD0RD_0RE1LF_1RC1LE_1RG---_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_1RD0LD_0LE1RF_1LC1RE_1LG---_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101100 d1=100100 d1a=- *)
Lemma sbc7_10158_12 : ~halts (TM_from_str "1RB1LG_0LC1LA_1RD0LB_0RE---_0RF0LG_1RA1RD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_1LD0RB_0LE---_0LF0RG_1LA1LD_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10158_13 : ~halts (TM_from_str "1RB1LG_0LC1LC_0LA1RD_0RE0LC_1LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RC_0RA1LD_0LE0RC_1RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10158_14 : ~halts (TM_from_str "1RB1LG_0LC1LC_0LA1RD_0RE0LF_1LF0RC_0RB---_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RC_0RA1LD_0LE0RF_1RF0LC_0LB---_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
