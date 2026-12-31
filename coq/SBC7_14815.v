(* SBC7_14815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_00 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LB_1LF---_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_01 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LG_1LF---_0LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_02 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LG_1LF---_0LB0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_03 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LG_1LF---_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_04 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0LG_1LF---_1LC0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_05 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA0RG_1LF---_0LB0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_06 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA1RG_1LF---_0LB0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_07 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1LD_0RA1RG_1LF---_0LB0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_08 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RD1RD_1LA0LB_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_09 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RF0LD_1RE0LB_1LA1LB_0RA---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14815_10 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RG1RD_1LA---_0RG0LF_1LB1RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14815_11 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LD0RB_1RA1LB_0RF0RA_1RA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14815_12 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LD0RB_1RA1RB_0RF0RA_1RA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14815_13 : ~halts (TM_from_str "1RB0RE_0LC1LB_1LD0RB_1RA1RB_0RF0RA_1RC1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14815_14 : ~halts (TM_from_str "1RB0RE_0LC1LB_1RD1LA_0RA0LG_0LF1RE_0RB1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RB_1LD1RA_0LA0RG_0RF1LE_0LB1RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
