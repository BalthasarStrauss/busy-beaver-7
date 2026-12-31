(* SBC7_14941.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14941) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14941_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_0LD1LE_1RF0LA_---0RA_0RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD0RC_0RD1RE_1LF0RA_---0LA_0LD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14941_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_1LA0RF_0RD0LB_1RA---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14941_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD0LC_1LA0RF_0RD0LB_1RA---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14941_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB0RF_---1LA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;1] [0] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14941_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB0RF_---1LA_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14941_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB1RF_---1LD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14941_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB1RF_---1LD_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14941_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB1RF_---1LD_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14941_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB1RF_---1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14941_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB1RF_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14941_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB1RF_---1RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14941_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_0RB1RF_---1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14941_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_1RF0LG_1RB---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14941_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0LC1RB_1RF1RB_1RB---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14941_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0RB0RE_0LF0RF_0LA1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
