(* SBC7_16322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_00 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF0LC_0RG1RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_01 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF1LF_0RG1RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_02 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_0LF1LG_0RB1RG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_03 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_1LF0LC_0RG1RB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_04 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_1LF0LC_0RG1RB_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_05 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_1LF0LC_0RG1RB_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_06 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_1LF0LG_0RG1RB_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_07 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_---0LA_1LF0LG_1RE1RB_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_08 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RA_0RE0LA_0LF0LG_0RB1RD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16322_09 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RC_0LA1LE_0LF0LB_0LG---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LC_0RA1RE_0RF0RB_0RG---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16322_10 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RF_1RA1RA_1LC0LA_0LD0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LF_1LA1LA_1RC0RA_0RD0LG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16322_11 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RG_---0LA_1LF0LC_0RF1RC_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16322_12 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LB_0RF0LA_0LA1RD_0LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16322_13 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LB_0RG0LA_1RF1RD_---1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16322_14 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LB_1RB0LA_0LF0RC_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1RB_1LB0RA_0RF0LC_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
