(* SBC7_13108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13108_00 : ~halts (TM_from_str "1RB0LB_0LC0LC_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RC_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13108_01 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RE1LD_1LB0RB_1LF0LA_0RC1RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RB0LB_1RF0RA_0LC1LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13108_02 : ~halts (TM_from_str "1RB0LB_0LC0LG_1LD0RD_1RE0RF_1RC1RA_---0LG_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RG_1RD0LD_1LE0LF_1LC1LA_---0RG_1RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13108_03 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF0LD_1LG0RG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF0RD_1RG0LG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13108_04 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_0RF0LD_1LG0RG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_0LF0RD_1RG0LG_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13108_05 : ~halts (TM_from_str "1RB0LB_0LC0RB_0RE0LD_1LA---_1RF---_1LC1LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_0LE0RD_1RA---_1LF---_1RC1RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13108_06 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE0LD_1LA---_1LF0RF_0LD0RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LE0RD_1RA---_1RF0LF_0RD0LG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13108_07 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RE1LD_1LE0LF_0RA1LF_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LE1RD_1RE0RF_0LA1RF_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13108_08 : ~halts (TM_from_str "1RB0LB_0LC0RB_1RG1LD_1LE1RE_1LF1LB_1LG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LB_1LG1RD_1RE1LE_1RF1RB_1RG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13108_09 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LE0LD_1RA0RE_1RF1RG_1LA1RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13108_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF---_1LG0RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF---_1RG0LG_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13108_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF---_1LG0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF---_1RG0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13108_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF0LD_1LG0RG_1LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF0RD_1RG0LG_1RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13108_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_0RF1LE_1LG0RG_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_0LF1RE_1RG0LG_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13108_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA---_1LC0RF_1LG0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA---_1RC0LF_1RG0LG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
