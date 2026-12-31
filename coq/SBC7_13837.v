(* SBC7_13837.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13837) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13837_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_0LG1RD_1LA0LC_1LD0RA_0LE0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_0RG1LD_1RA0RC_1RD0LA_0RE0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13837_01 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA0LD_0LE0RG_1LA1RE_1RD---_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13837_02 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA1LD_1LC0LF_1LB---_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13837_03 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA1LD_1LC1LF_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13837_04 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA1LD_1LC1LF_1LB---_0RG0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13837_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA1RD_1RE0RF_1LA1LC_1RG---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13837_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RF1LD_0RA0RF_1LA1RE_1RD0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13837_07 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1LD_0RA0RF_1LA1RC_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13837_08 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1LD_0RA0RF_1LA1RC_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13837_09 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LA1RD_0RB1LA_1RD0LA_0RG---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13837_10 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LD0RB_0RA0RF_1LA1RE_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13837_11 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LF1LD_0LE0RB_0RC1LB_0RG---_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13837_12 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LF1RD_1LA0LG_1LD0RA_0LE0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1RF1LD_1RA0RG_1RD0LA_0RE0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13837_13 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_0LE0RC_1LA1RE_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13837_14 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_0LE0RC_1LA1RE_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
