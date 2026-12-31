(* SBC7_17318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_17318_00 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RC1LD_1LE0RF_0LB0LC_---0RA_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LC1RD_1RE0LF_0RB0RC_---0LA_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_17318_01 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RC1LD_1LE0RF_0LB0LC_---0RA_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_1LC1RD_1RE0LF_0RB0RC_---0LA_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17318_02 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LD0LB_0LE---_1RA0LG_0LE0RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_0RD0RB_0RE---_1LA0RG_0RE0LG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17318_03 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB0LB_1RD1LC_0RA---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17318_04 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB0LB_1RD1LC_0RA---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_05 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LB_1RC0LA_---0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_06 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LB_1RC0LA_---0RA_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_07 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LB_1RC0LA_---0RG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_08 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LB_1RC0LA_---0RG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_09 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LB_1RC0LA_0LB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_10 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LB_1RC0LA_0RA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_11 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LB_1RC0LA_0RC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17318_12 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA0LD_0LE0LF_1RC0LA_1LC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17318_13 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RF1LD_1LE0RA_0LB0LC_0LD1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_0LF1RD_1RE0LA_0RB0RC_0RD1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17318_14 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LC_0RE1RE_0LB1RA_0RG1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
