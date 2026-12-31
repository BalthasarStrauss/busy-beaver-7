(* SBC7_19147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19147_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LC0LD_1LF1RA_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19147_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RB0LD_1LC0LD_1LF1RC_0RB0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19147_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RC0LD_1LE1RE_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19147_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC1RB_0LF0RA_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19147_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC1RD_0LF0RA_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19147_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LE0LG_1LA0LF_0LC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RE0RG_1RA0RF_0RC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19147_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LE0RB_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19147_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LE0RB_0RF0LG_0RA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19147_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LE1LG_1LA0LF_0LC1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RE1RG_1RA0RF_0RC1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19147_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LE1LG_1LA0LF_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RE1RG_1RA0RF_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19147_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LE1RE_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19147_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE0RB_0RF1LG_0RA0LB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19147_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RE_0RF0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19147_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_0LE0LF_1RF0LC_0RA1LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19147_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RG0LD_0LE0LG_1RF0LG_0RA---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
