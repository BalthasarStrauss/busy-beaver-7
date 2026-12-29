(* SBC7_4978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_00 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1LE1RG_1RC0LD_1RA1RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_01 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1LE1RG_1RC0LD_1RA1RD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_02 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_03 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RA0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_04 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_05 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4978_06 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_07 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RF_1RD0LB_1RC1LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_08 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RG_0RE---_1RC1LF_1RG0LD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_09 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD0RG_1LE---_1RC0LF_1LE1RD_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4978_10 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RF_0RB1RG_0LF0RD_1RB0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_11 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LD1RG_1LE---_1RC0LF_1RB1LF_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_12 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0RG_0LE---_1RC0LF_1LE1RF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0000 d1=0100 d1a=1 *)
Lemma sbc7_4978_13 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD1RB_1LC0RA_0LF0LE_1LD1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD1LB_1RC0LA_0RF0RE_1RD1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;0;0] [0;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4978_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_0LD0RF_1LE0LG_1RC0LD_1RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
