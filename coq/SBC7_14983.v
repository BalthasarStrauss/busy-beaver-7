(* SBC7_14983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14983_00 : ~halts (TM_from_str "1RB0RF_0LC1RF_0RA0LD_1LE0RC_1RA0LB_0RG---_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D B [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14983_01 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LD0RD_0RE0LD_1LB1RA_0RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14983_02 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LD0RD_0RE0LD_1LB1RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14983_03 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LD0RD_0RE0LD_1LB1RA_0RE0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14983_04 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LD0RD_0RE0LD_1LB1RA_0RE1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14983_05 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE0RD_0RB1RC_1RD0LE_0RC1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14983_06 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LB_1RE0RE_1RA0LB_1LC1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14983_07 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LB_1RE0RE_1RA1RA_1LC0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14983_08 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LB_1RE0RE_1RA1RA_1LC1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14983_09 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LB_1RE0RE_1RA1RA_1LC1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14983_10 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LB_1RE0RE_1RA1RA_1LC1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14983_11 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LB_1RE0RE_1RA1RF_1LC0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14983_12 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RD0LB_1RE0RE_1RA1RF_1LC1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14983_13 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RE1LD_1LB0RB_0RD---_1LA0LG_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LE1RD_1RB0LB_0LD---_1RA0RG_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14983_14 : ~halts (TM_from_str "1RB0RF_0LC1RF_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
