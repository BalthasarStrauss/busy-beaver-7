(* SBC7_19587.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19587) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_00 : ~halts (TM_from_str "1RB1LD_1LC0LD_---0RA_0LE0RF_1RA0LA_1RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_01 : ~halts (TM_from_str "1RB1LD_1LC0LD_---0RA_0LE0RF_1RA0LA_1RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_02 : ~halts (TM_from_str "1RB1LD_1LC0LD_0RA0RA_0LE0RF_1RA0LA_1RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_03 : ~halts (TM_from_str "1RB1LD_1LC0LD_0RC0RA_0LE0RF_1RA0LA_1RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19587_04 : ~halts (TM_from_str "1RB1LD_1LC0LD_0RE0RD_0RE1RC_1LF1RG_0LB---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_05 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RF0LA_1RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_06 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RE0RA_0LE0RC_1RF0LA_1RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_07 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RF0RA_0LE0RC_1RA0LA_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_08 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RF0RA_0LE0RC_1RA0LA_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_09 : ~halts (TM_from_str "1RB1LD_1LC0LD_1RG0RA_0LE0RF_1RA0LA_1RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_10 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RA0LB_1RE---_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19587_11 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RB1RA_---1LB_1LA1LF_1RG1RB_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RE_0LB1LA_---1RB_1RA1RF_1LG1LB_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19587_12 : ~halts (TM_from_str "1RB1LD_1LC0LE_0RE0RD_0LG0RC_1RF1RD_1LA---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RE_0LE0LD_0RG0LC_1LF1LD_1RA---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19587_13 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RA0LB_---1RE_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19587_14 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RD0LB_---1RE_0LA0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
