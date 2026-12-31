(* SBC7_11725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LG0RF_0RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LG0RF_0RG1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_0LG0RF_1RG1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_0RG1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_1RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_1RG1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_1RG1RA_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11725_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_1RG1RA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
