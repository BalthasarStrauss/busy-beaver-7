(* SBC7_13050.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13050) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_00 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RE1LD_1LB0RB_0RD0LA_1RG---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RB0LB_0LD0RA_1LG---_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13050_01 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RE1LD_1LE0RG_0RA1LB_---1RA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RE0LG_0LA1RB_---1LA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13050_02 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RE1LD_1LE0RG_0RA1LB_---1RG_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RE0LG_0LA1RB_---1LG_1LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_03 : ~halts (TM_from_str "1RB0LB_0LC0LG_0LF1RD_0RE1LG_1LC1LA_1RB1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_0RF1LD_0LE1RG_1RC1RA_1LB1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_04 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF---_1LG0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF---_1RG0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_05 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF0RG_1LG1LC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF0LG_1RG1RC_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_06 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE0LD_1LA0RF_1LD1LA_---1RG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LE0RD_1RA0LF_1RD1RA_---1LG_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_07 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE1LD_0LE0RF_0RF1LG_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LE1RD_0RE0LF_0LF1RG_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13050_08 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RE1RD_0RE---_1LF1RG_0LG0RA_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_09 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD0LD_0RE0RG_1LB1RF_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13050_10 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RF1LD_1RC1LE_1RB0LF_1RG0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13050_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF1LG_1LC0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF1RG_1RC0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13050_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13050_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC1LG_1RE0LC_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC1RG_1LE0RC_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13050_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA0LG_1RF0RE_1LC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA0RG_1LF0LE_1RC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
