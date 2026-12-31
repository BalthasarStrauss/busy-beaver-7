(* SBC7_16530.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16530) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16530_00 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RF_0RA0LE_1RB1LC_0LA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA0LF_0LA0RE_1LB1RC_0RA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16530_01 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RF_0RA0LE_1RB1LC_0LE0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA0LF_0LA0RE_1LB1RC_0RE0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16530_02 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RF_0RE0LE_1RB1LC_0LA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA0LF_0LE0RE_1LB1RC_0RA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16530_03 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0RF_0RE0LE_1RB1LC_0LE0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA0LF_0LE0RE_1LB1RC_0RE0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16530_04 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA1RD_0RF0LE_0RF1LA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16530_05 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LB1RC_1LE1RF_0LF0LD_0LA0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RB1LC_1RE1LF_0RF0RD_0RA0LC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16530_06 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LB1RC_1LE1RF_1LF0LD_0LA0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RB1LC_1RE1LF_1RF0RD_0RA0LC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16530_07 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LD1RB_0RE1RD_0RB1LF_0LA---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RD_1RD1LB_0LE1LD_0LB1RF_0RA---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_16530_08 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD0RD_1LE0RA_1LA0LF_1RB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD0LD_1RE0LA_1RA0RF_1LB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_16530_09 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD0RD_1LE0RA_1LA0LF_1RB0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD0LD_1RE0LA_1RA0RF_1LB0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_16530_10 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD0RD_1LE0RA_1LA0LF_1RB0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD0LD_1RE0LA_1RA0RF_1LB0RB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16530_11 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RC_0LA---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LC_0RA---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16530_12 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RB_0RE0LF_1LF0RG_0LA---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LB_0LE0RF_1RF0LG_0RA---_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16530_13 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RE_1LB0LB_0RF0LA_1RB1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LE_1RB0RB_0LF0RA_1LB1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16530_14 : ~halts (TM_from_str "1RB1LG_0RC1LE_0LD1RF_1LB---_0LC0LA_0RA0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RE_0RD1LF_1RB---_0RC0RA_0LA0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
