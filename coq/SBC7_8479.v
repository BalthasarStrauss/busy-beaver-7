(* SBC7_8479.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8479) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_00 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0RB_1LB1RG_0RD1LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_01 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0RB_1LB1RG_1LE0RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_02 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0RG_1LB---_0RD0RC_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_03 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE0RG_1LB---_0RD0RC_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_04 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_05 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_06 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_07 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_1LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_08 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RC_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_09 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1LD_0LE1LF_1LB0RB_0RE0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_8479_10 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RA1RD_0LE0RB_1LB1LD_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8479_11 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RD1RC_1LE1RA_0LA0RG_0LE---_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8479_12 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LA0LD_1RA1LD_---0LD_0RB0RG_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100111 d1=101101 d1a=1011 *)
Lemma sbc7_8479_13 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC0LG_0LF0LD_0RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1RA0LD_1LC0RG_0RF0RD_0LB0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100111 d1=101101 d1a=1011 *)
Lemma sbc7_8479_14 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LA0RD_1RC0LG_0LF0LD_0RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_1RA0LD_1LC0RG_0RF0RD_0LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1;1] [1;1;1] 15000%N. Qed.
