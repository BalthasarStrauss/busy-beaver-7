(* SBC7_18800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RF_0LB1RC_0LB0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LF_0RB1LC_0RB0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RF_0LB1RC_0LB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LF_0RB1LC_0RB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_02 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RF_0LB1RC_0LB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LF_0RB1LC_0RB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE1LF_0LB1RC_0RG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE1RF_0RB1LC_0LG---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RE_0LB0RF_0LB0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LE_0RB0LF_0RB0RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18800_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0RE1LF_0LB1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0LE1RF_0RB1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18800_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0RE1LF_0LB1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0LE1RF_0RB1LC_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18800_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LA_1LE0RF_0RE1LF_0LB1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RA_1RE0LF_0LE1RF_0RB1LC_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LF_1LE0RE_0LB0RF_0LB0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RF_1RE0LE_0RB0LF_0RB0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1LG_1LE0RE_0LB0LF_0RB---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1RG_1RE0LE_0RB0RF_0LB---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_10 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1RC_1LE0RE_0LB1RF_0LC0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1LC_1RE0LE_0RB1LF_0RC0RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_11 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD1RF_1LE0RE_0LB0LF_0RB1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD1LF_1RE0LE_0RB0RF_0LB1RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18800_12 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18800_13 : ~halts (TM_from_str "1RB0LG_1RC1LF_0LD0RD_0LB1RE_0RF0LA_1LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RF_0RD0LD_0RB1LE_0LF0RA_1RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18800_14 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD0RB_1LE0RA_1RB0LF_---0LA_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
