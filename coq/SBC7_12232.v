(* SBC7_12232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=01 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12232_00 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12232_01 : ~halts (TM_from_str "1RB1RG_0LC1LC_1RE1LD_0LC0LG_1LB0RF_---0RA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12232_02 : ~halts (TM_from_str "1RB1RG_0LC1LC_1RE1LD_0LC1LB_1LB0RF_---0RA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12232_03 : ~halts (TM_from_str "1RB1RG_0LC1LC_1RE1LD_0LC1LD_1LB0RF_---0RA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12232_04 : ~halts (TM_from_str "1RB1RG_0LC1LC_1RE1LD_0LC1RB_1LB0RF_---0RA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12232_05 : ~halts (TM_from_str "1RB1RG_0LC1LD_0LA1RD_1LE1LG_1RE0RF_1LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_0RA1LD_1RE1RG_1LE0LF_1RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_12232_06 : ~halts (TM_from_str "1RB1RG_0LC1LD_0LD1LC_1RE1LC_1LB0RF_---0RA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_12232_07 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LA_0RF0LE_0LC0RC_0RA---_1RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12232_08 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12232_09 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12232_10 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LB_0RE---_1RA1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12232_11 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RD1LB_0RE---_1RA1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12232_12 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RE1LD_0LB0RG_0RF---_0RA0RE_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12232_13 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RE1LD_0LB1LE_0RF0LA_0RA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12232_14 : ~halts (TM_from_str "1RB1RG_0LC1LD_1RE1LD_0LB1LE_0RF0LA_0RA0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
