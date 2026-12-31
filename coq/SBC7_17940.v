(* SBC7_17940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_00 : ~halts (TM_from_str "1RB0LB_0LC0LG_1RF1LD_1LE0RB_0LC1RF_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1LF1RD_1RE0LB_0RC1LF_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_01 : ~halts (TM_from_str "1RB0LB_0LC0RA_0LE0LD_0RE---_1RF1LG_0RG1LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LA_0RE0RD_0LE---_1LF1RG_0LG1RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17940_02 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE1LD_1LE0LF_0RA1LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LE1RD_1RE0RF_0LA1RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_03 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC0LG_1RE0LC_1RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC0RG_1LE0RC_1LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17940_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1RF0RA_1LG0RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1LF0LA_1RG0LE_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17940_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1RF0RE_1LG0RE_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1LF0LE_1RG0LE_1RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF0LD_1LA---_0RF0RA_1LG1LA_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF0RD_1RA---_0LF0LA_1RG1RA_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17940_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF1LD_1LE1LG_0LC1RF_0RD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF1RD_1RE1RG_0RC1LF_0LD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG0LD_1LA---_1RF0RE_1LC0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG0RD_1RA---_1LF0LE_1RC0LE_1RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17940_11 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LE1LD_1LE---_1RB1LB_1RE1RG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RE1RD_1RE---_1LB1RB_1LE1LG_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17940_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LC_1RE1LB_0RA0RF_1RD1LF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RC_1LE1RB_0LA0LF_1LD1RF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17940_13 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RF1LD_1LA0RG_---0LC_0RD1LE_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LF1RD_1RA0LG_---0RC_0LD1RE_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17940_14 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RE1LD_1LB0RB_0RD0LA_0RG---_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LE1RD_1RB0LB_0LD0RA_0LG---_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
