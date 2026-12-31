(* SBC7_18909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18909_00 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LF_0RD0LD_0LB1LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18909_01 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LF_0RF0LD_0LB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18909_02 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LG_0LF0LD_0LG---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18909_03 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LG_0LF0LD_0RB---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18909_04 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LG_1LF0LD_1RB---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18909_05 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0LG_1LF0LD_1RE---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_18909_06 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0RG_0LC0LF_1LE0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_18909_07 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0RG_0LG0LF_1LE0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=011 *)
Lemma sbc7_18909_08 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE0RG_1LG0LF_1LE0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18909_09 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RE0LD_1LC1RD_1RA1LF_---0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_18909_10 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD0LF_1RE1LG_0RA0LB_0RD---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD0RF_1LE1RG_0LA0RB_0LD---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_18909_11 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD0LF_1RE1LG_0RA0LB_0RD---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD0RF_1LE1RG_0LA0RB_0LD---_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18909_12 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_1RE1LF_0RF0LB_1LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LE_1LE1RF_0LF0RB_1RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18909_13 : ~halts (TM_from_str "1RB0RC_1LB0LC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18909_14 : ~halts (TM_from_str "1RB0RC_1LB0LC_0RD1LE_1LE1RF_0LF0RA_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
