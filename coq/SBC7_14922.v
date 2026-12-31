(* SBC7_14922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14922_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LG0LD_1RE1LF_0LF---_1RA0LC_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0RB0LG_1LF1RD_0LD---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0RB1LE_0LF0RB_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_0LB1RE_0RF0LB_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0RB1LF_0LA1RD_0LD1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14922_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1LD_0LB0LF_0LF---_0RA0LC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA1RD_0RB0RF_0RF---_0LA0RC_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_05 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_08 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1RD_0RE0LD_1LB1RF_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_09 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LC_0LE0RG_0RB0RF_0LB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_10 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LC_1LE0RG_0RB0RF_---0LB_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_11 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LC_1LE0RG_0RD1RF_---1LB_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LC_1LE0RG_0RD1RF_---1LD_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_14922_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD1LB_---0LE_1LG1LF_0LG0LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD1RB_---0RE_1RG1RF_0RG0RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14922_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RE0LD_0RB0LA_0LF0RF_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
