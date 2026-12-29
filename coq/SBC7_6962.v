(* SBC7_6962.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6962) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6962_00 : ~halts (TM_from_str "1RB1LA_0RC0LG_0RD0RB_1LE0RA_1LF---_0LG0RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6962_01 : ~halts (TM_from_str "1RB1LA_0RC0LG_0RD0RB_1LE0RA_1LF---_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_6962_02 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LB0LD_1LE0RF_1RF1LC_1RD0RA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6962_03 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RE_0LE0RA_0RF1LD_0LA0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6962_04 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RE_0LE0RA_0RF1LD_0LA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6962_05 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD1RE_0LE0RA_0RF1LD_0LA0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_06 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LE_1LE---_1LG1LF_0LG0LD_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RE_1RE---_1RG1RF_0RG0RD_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_07 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LE_1LE---_1LG1LF_0LG0LD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RE_1RE---_1RG1RF_0RG0RD_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_08 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LF_1LE0LB_0RA0RF_1LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RF_1RE0RB_0LA0LF_1RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_09 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LF_1LE0LB_0RA1RF_1LD1LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RF_1RE0RB_0LA1LF_1RD1RG_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_10 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LF_1LE0LB_1RB1LC_1RG---_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RF_1RE0RB_1LB1RC_1LG---_0RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_11 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0LG_1LE0LB_0RA0RF_1LC1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0RG_1RE0RB_0LA0LF_1RC1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_12 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD0RF_1LE0LB_0RA1LC_0LG1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD0LF_1RE0RB_0LA1RC_0RG1RF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_13 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1LF_1LE0LB_0RA1LC_0RF0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1RF_1RE0RB_0LA1RC_0LF0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6962_14 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1LF_1LE0LB_0RA1LC_1RF0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LA_0RD1RF_1RE0RB_0LA1RC_1LF0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
