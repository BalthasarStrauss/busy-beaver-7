(* SBC7_7240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_00 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LB_1LF0LA_1RC0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RB_1RF0RA_1LC0LG_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_01 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LB_1LF0LA_1RC1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RB_1RF0RA_1LC1LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_02 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LF_0RF0LA_1RC0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RF_0LF0RA_1LC0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_03 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LF_0RF0LA_1RC0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RF_0LF0RA_1LC0LG_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_04 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LF_0RF0LA_1RC1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RF_0LF0RA_1LC1LG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_05 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LF_0RF0LA_1RC1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RF_0LF0RA_1LC1LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_06 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LF_1LF0LA_1RC0RG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RF_1RF0RA_1LC0LG_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7240_07 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0RD_1RE0LF_1LF0LA_1RC1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0LD_1LE0RF_1RF0RA_1LC1LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7240_08 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA1LD_0RE---_1LC0LC_0RG1LF_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA1RD_0LE---_1RC0RC_0LG1RF_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7240_09 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA1LD_0RE---_1LC0LC_0RG1RB_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA1RD_0LE---_1RC0RC_0LG1LB_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7240_10 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LE0RD_1RE1LA_0LD0LG_0RC---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RE0LD_1LE1RA_0RD0RG_0LC---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_7240_11 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LE0RD_1RE1LA_0LD0LG_0RC---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RE0LD_1LE1RA_0RD0RG_0LC---_0RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7240_12 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LF0RD_1RE---_0LF1RG_0LA1RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7240_13 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LF0RD_1RE---_0RB1RG_0LA1RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7240_14 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LF0RD_1RE---_0RC1RG_0LA1RG_0RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
