(* SBC7_15673.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15673) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_00 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE0RG_0RB0LC_1RC---_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_01 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE0RG_0RB0LE_1RC---_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_02 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RF_0RB0LC_1RC0LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_03 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RF_0RB0LE_1RC0LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_04 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LC_1RC---_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_05 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LC_1RC---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_06 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LC_1RC1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_07 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LC_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_08 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LC_1RG---_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_09 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LE_1RC---_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_10 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LE_1RC---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LE_1RC1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15673_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0RE1RG_0RB0LE_1RG---_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15673_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_1LE0LG_1LB1LB_0RD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1RD_1RE0RG_1RB1RB_0LD1LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15673_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_1LE1RB_1LB0LG_0RD1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1RD_1RE1LB_1RB0RG_0LD1LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
