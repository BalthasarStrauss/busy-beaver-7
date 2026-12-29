(* SBC7_1775.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1775) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1775_00 : ~halts (TM_from_str "1RB0LC_0LA1LF_1LD1LE_0RC0LB_1LA1LF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RF_1RD1RE_0LC0RB_1RA1RF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1775_01 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD1LB_1RE0LD_1RF---_0RG0LG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1775_02 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD1LC_1RE1LA_1RA1RF_0RE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1775_03 : ~halts (TM_from_str "1RB0LC_0LA1LG_0LD---_1RE1LB_1RF0RG_1LD1LE_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_0RD---_1LE1RB_1LF0LG_1RD1RE_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1775_04 : ~halts (TM_from_str "1RB0LC_0LA1LG_0LD1RE_1RE1LF_0RF0LB_1LC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_0RD1LE_1LE1RF_0LF0RB_1RC0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1775_05 : ~halts (TM_from_str "1RB0LC_0LA1LG_1LD1LB_0RE1LC_1LA1RF_0RD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RG_1RD1RB_0LE1RC_1RA1LF_0LD1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_06 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE---_0RF0RD_1LB1RC_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_1775_07 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE---_0RF0RG_1LB1RC_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_08 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE0LF_0RF0RD_1LB1RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_09 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE0LF_0RF0RD_1LB1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_10 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE1RA_0RF0RD_1LB1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_11 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE1RA_0RF0RD_1LB1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_12 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE1RA_0RF0RD_1LG1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_13 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE1RA_0RF0RD_1LG1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1775_14 : ~halts (TM_from_str "1RB0LC_0LA1LG_1RD1LB_0RE1RA_0RF0RD_1RA1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
