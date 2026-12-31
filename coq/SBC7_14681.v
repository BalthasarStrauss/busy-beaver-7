(* SBC7_14681.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14681) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14681_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1RD_1RG1LE_0RA0LF_0LD1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14681_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1RD_1RG1LE_0RA0LF_0LD1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14681_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RB1RD_1RG1LE_0RA0LF_0LD1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14681_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RG1LD_1LA0RF_0RF0RB_1RA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14681_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LE_0LF0LG_0RA0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RE_0RF0RG_0LA0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14681_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LE_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14681_06 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD0LC_1LE1LG_0LF---_0RA0RF_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD0RC_1RE1RG_0RF---_0LA0LF_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14681_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0LD_1LC0LF_0RA0RG_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14681_08 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0LD_1LC0LF_0RA1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14681_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0RD_0RB0LB_1RD1RB_1RG---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14681_10 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF0LD_0LE1RB_0RB1RB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14681_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF0LD_0RE0LF_0LB0RC_0RA0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14681_12 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF0LD_0RE1LD_0LB0LF_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14681_13 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF0LD_0RE1RB_0LB---_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14681_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF0LD_1LE0LF_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
