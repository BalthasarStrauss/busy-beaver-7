(* SBC7_7222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7222_00 : ~halts (TM_from_str "1RB1LB_0LC0RB_0RA1RD_1LE0LG_1RB0LF_1LD0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LB_0LA1LD_1RE0RG_1LB0RF_1RD0LC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_01 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE---_0RF0LC_1LB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_02 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE---_0RF0LC_1LF1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_03 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE---_0RF0LC_1LF1RG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_04 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE---_0RF0LC_1LF1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7222_05 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE---_0RF0LC_1LF1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_06 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE---_0RF0LC_1LF1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_07 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE---_0RF0LF_1LG1RG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_08 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE0RA_1RF0LC_1LD1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_09 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_0RE0RA_1RF0LC_1LE1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_10 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_1LC0RE_0RF0LC_1LB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_11 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_1LC0RE_0RF0LC_1LG1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_12 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_1LE---_1LB1RF_0RA0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_13 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_1LE---_1LF1RF_0RA0RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7222_14 : ~halts (TM_from_str "1RB1LB_0LC0RC_0LA1RD_1LE---_1LF1RF_0RA0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
