(* SBC7_12212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12212_00 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12212_01 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RA1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12212_02 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12212_03 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_0RE0RF_1LB1RC_0RA1RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12212_04 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RG1LD_1LE0RA_0RF0LB_---1LB_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LG1RD_1RE0LA_0LF0RB_---1RB_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12212_05 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RG1LD_1LE0RA_0RF0LB_---1LB_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RF_1LG1RD_1RE0LA_0LF0RB_---1RB_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12212_06 : ~halts (TM_from_str "1RB1RG_0LC0LG_0RD1RD_0RE---_1LF1RA_0LA0RB_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12212_07 : ~halts (TM_from_str "1RB1RG_0LC0LG_0RE0RD_1RE---_1RF0RB_0LA1RC_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12212_08 : ~halts (TM_from_str "1RB1RG_0LC0LG_0RE0RD_1RE---_1RF0RB_0LA1RC_1LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12212_09 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE1LD_0LB0LB_0RF0RE_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12212_10 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE1LD_0LB0LF_0RF---_0RA0RE_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12212_11 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE1LD_0LB0LF_0RF---_0RA0RE_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12212_12 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE1LD_0LB0LF_0RF---_0RA0RE_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_12212_13 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE1LD_0LB0RB_0RF0RB_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12212_14 : ~halts (TM_from_str "1RB1RG_0LC0LG_1RE1LD_0LB0RC_0RF0RE_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
