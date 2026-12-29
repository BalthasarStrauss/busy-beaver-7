(* SBC7_381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_381_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1LB_1RA0LF_0LG1LD_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_381_01 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1LB_1RA0LF_1LG1LD_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_381_02 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1LG_1RA0LF_0LG1LD_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_381_03 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RB_1RG0LF_0RC1LD_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_381_04 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RE_1RA0LF_0LG1LD_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_381_05 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LE1RE_1RA0LF_1LG1LD_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_06 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_0LF0LF_1RA1LD_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_07 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_0LF0LF_1RA1LD_1RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_08 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_0LF0LF_1RA1LD_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_0LF0RD_1RA1LD_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_10 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RD0LF_1RA1LD_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RD0LF_1RA1LD_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RD0LF_1RA1LD_1RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_381_13 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RD0LF_1RA1LD_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=110010 d1a=11001 *)
Lemma sbc7_381_14 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0RG_0LF0LF_1RG1RC_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [1;0;0] 15000%N. Qed.
