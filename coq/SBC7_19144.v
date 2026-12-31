(* SBC7_19144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19144_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0RD0LB_0RA0RG_1RB0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19144_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0RD0LB_0RA0RG_1RB1LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19144_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_0RD0LB_0RA0RG_1RB1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19144_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1RD_---0LE_1RF1LC_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19144_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LE1RD_0RB0LD_1RF0LD_0RB1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19144_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LG0LD_1LA---_0RA1LA_0RB0LB_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=1 *)
Lemma sbc7_19144_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LG0LD_1LA---_0RA1LA_0RB0LB_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=1 *)
Lemma sbc7_19144_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LG0LD_1LA1LD_0RA1LA_0RB0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19144_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LG0RD_---0LE_1RF1RC_0RB0LB_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19144_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_0LE0LC_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19144_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_0LE0LC_1RF0LG_0RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19144_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_0LE0LG_1RF0LG_0RG---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19144_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_1LE0LG_1LA0LF_0LC1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LA0RD_1RE0RG_1RA0RF_0RC1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19144_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_1LE1LG_1LA0LF_0LC1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LA0RD_1RE1RG_1RA0RF_0RC1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19144_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RA0LD_1LE1LG_1LA0LF_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LA0RD_1RE1RG_1RA0RF_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
