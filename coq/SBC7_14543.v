(* SBC7_14543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_00 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LG0RD_1LA---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14543_01 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LG1RD_0LB1LD_0RF---_1LC1RA_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14543_02 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LG1RD_0LB1LD_0RF---_1LC1RA_1RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_03 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LG1RD_1RE---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14543_04 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LA0LD_1RE1LF_0RF---_1LG1RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_1RA0RD_1LE1RF_0LF---_1RG1LA_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_05 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF0RD_1LA---_0RF0RA_1RC0LG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_06 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF0RD_1LA---_0RF0RA_1RC0LG_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_07 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF0RD_1LA---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_08 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF1RD_1RE---_0RF0RA_1RC0LG_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_09 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF1RD_1RE---_0RF0RA_1RC0LG_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_10 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LF1RD_1RE---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_11 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LG0RD_1LA---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_12 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LG1RD_1RE---_0RF0RA_1RC0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14543_13 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RB0LD_1LC1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14543_14 : ~halts (TM_from_str "1RB0RB_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
