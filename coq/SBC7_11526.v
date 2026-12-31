(* SBC7_11526.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11526) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11526_00 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11526_01 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_1RC0RD_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11526_02 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_1RC0RD_0LG1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11526_03 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_0RF0LG_1RC0RD_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11526_04 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_0RF0RG_1RC0RD_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11526_05 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_0RF0RG_1RC0RD_0LG1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11526_06 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_0RF0RG_1RC0RD_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11526_07 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_1RF0LA_1RC0LG_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11526_08 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA---_1RF0LA_1RC1LG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11526_09 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_0RA0RG_1RF0LA_1RC1LD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11526_10 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RD1LB_1LA---_0RF0LA_1LB1RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11526_11 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RE1LD_1LB1LF_0RD0LG_0RA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_1LE1RD_1RB1RF_0LD0RG_0LA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11526_12 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RF1RD_1LB1RG_0RD0LD_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_11526_13 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LD1LB_1LE0LE_0RA0RG_0RE---_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11526_14 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LF1LD_1LE0RA_1RD0LC_0RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
