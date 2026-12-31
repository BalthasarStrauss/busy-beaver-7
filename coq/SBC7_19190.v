(* SBC7_19190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19190_00 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RA_1RE0LF_1RC1LB_1RE1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19190_01 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0101 d1a=01 *)
Lemma sbc7_19190_02 : ~halts (TM_from_str "1RB0RG_0RC0LD_1LD1RE_0LE0LG_0RA1LF_1LB0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RD_1RD1LE_0RE0RG_0LA1RF_1RB0RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F D [1] [1] [0;1] [1] [0;0;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19190_03 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD---_1LE1RD_1RF0LD_1RA0RF_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19190_04 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD1RG_1RE1LF_0LD---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19190_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD---_1LA1RA_0LF1LE_1RF1RA_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19190_06 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LE1RA_0LF1LE_1RG1RA_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_19190_07 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RF_0LE1LA_1RE1LC_---0RA_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19190_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LA_1LB0RE_1RC1LF_0RF0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19190_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19190_10 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19190_11 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19190_12 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19190_13 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19190_14 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB0RD_1LF1LB_1RD0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
