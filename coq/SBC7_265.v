(* SBC7_265.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 265) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_265_00 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_1LB1LA_0RG0RE_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_265_01 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_265_02 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_265_03 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LF_1LB---_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_265_04 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LF_1LB0RA_0RG0RE_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_265_05 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LF_1LB1LA_0RG0RE_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_265_06 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1RD_1LB1LG_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_265_07 : ~halts (TM_from_str "1RB---_0LC1RF_0RF0LD_0LE1RG_0RC1LB_1LD1LG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0LF0RD_0RE1LG_0LC1RB_1RD1RG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_265_08 : ~halts (TM_from_str "1RB---_0LC1RF_1LA0LD_0LE0RD_1LC0RG_1RE1RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_265_09 : ~halts (TM_from_str "1RB---_0LC1RF_1LA0LD_0LE0RD_1LC0RG_1RE1RA_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_265_10 : ~halts (TM_from_str "1RB---_0LC1RF_1LA0LD_0LE1LC_1LC0RG_1RE1RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_265_11 : ~halts (TM_from_str "1RB---_0LC1RF_1LA0LD_0LE1LC_1LC0RG_1RE1RA_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_265_12 : ~halts (TM_from_str "1RB---_0LC1RF_1LA0LD_1LE0RA_1RF0LB_1LC1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RA0RD_1RE0LA_1LF0RB_1RC1LG_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_265_13 : ~halts (TM_from_str "1RB---_0LC1RF_1LD0RB_0LE1LG_0RA0RC_1LG0RE_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_265_14 : ~halts (TM_from_str "1RB---_0LC1RF_1LD0RD_1RE0LF_1RF0RA_1LG0LC_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RD0LD_1LE0RF_1LF0LA_1RG0RC_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.
