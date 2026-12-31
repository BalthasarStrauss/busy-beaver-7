(* SBC7_10902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_10902_00 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_10902_01 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10902_02 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_0RA0LB_1RF---_1RG1RG_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10902_03 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1LD_1LA0LC_1RD0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_10902_04 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1RC_0LE0LB_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_10902_05 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1RC_1LE0LB_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_10902_06 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1RC_1LE0LB_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_10902_07 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1RC_1LE0LB_1RF---_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10902_08 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10902_09 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10902_10 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LD1RC_1RB0LB_1RF---_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10902_11 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LE0LD_1LA1LB_1LD0RF_1LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_1RE0RD_1RA1RB_1RD0LF_1RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10902_12 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LE0LD_1LA1LB_1LF0RF_1LA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LE_1RE0RD_1RA1RB_1RF0LF_1RA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10902_13 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LE1LD_0RA---_1RF0LB_0RG0RD_0LB0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10902_14 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LE1LD_0RA---_1RF0LB_0RG0RD_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
