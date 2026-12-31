(* SBC7_10908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10908_00 : ~halts (TM_from_str "1RB1RC_0LC0RF_0LE0RD_1LC1RE_1RF0LA_0RD1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10908_01 : ~halts (TM_from_str "1RB1RC_0LC0RF_0RF0LD_0LE---_1RC1LB_1LD1RG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_0LF0RD_0RE---_1LC1RB_1RD1LG_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10908_02 : ~halts (TM_from_str "1RB1RC_0LC0RF_0RF0LD_0LE---_1RC1LB_1LD1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC0LF_0LF0RD_0RE---_1LC1RB_1RD1LG_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10908_03 : ~halts (TM_from_str "1RB1RC_0LC0RF_0RG0RD_0LE---_1RF0LF_0RG0LC_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10908_04 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_0RA1RE_1RG---_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10908_05 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_0RA1RE_1RG---_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10908_06 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_0RA1RE_1RG---_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10908_07 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_0RA1RE_1RG---_1RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10908_08 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_0RA1RE_1RG---_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10908_09 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LA1LD_0LE0LB_0RA1RE_1RG---_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_10908_10 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_0LE0LB_0RA0LF_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_10908_11 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_0LE0LB_0RA1LF_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_10908_12 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_0LE0LB_0RA1LF_1RG---_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_10908_13 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_0LG0LE_1RF---_0LG0RA_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_10908_14 : ~halts (TM_from_str "1RB1RC_0LC0RF_1LD1RC_0RE0LB_0RA0LF_1RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
