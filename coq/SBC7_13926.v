(* SBC7_13926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13926_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_1LB0RF_1LA1RB_1RG---_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13926_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LE_1LB0RF_1LA1RB_1RG---_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13926_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LF_1LE---_1LA1LG_1RB1LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0RF_1RE---_1RA1RG_1LB1RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13926_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LF_1LE---_1LA1LG_1RB1LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0RF_1RE---_1RA1RG_1LB1RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13926_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LG_0LE0RF_1LA1RB_1RG---_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13926_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_0RD0LG_1LE---_1LA1LG_1RB1LD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0LD0RG_1RE---_1RA1RG_1LB1RD_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13926_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0RE_0RF0LB_1RA1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13926_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0RE_0RF0LB_1RA1RG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13926_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0RE_0RF1LD_1RA1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13926_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD---_1LA0RE_0RF1LD_1RA1RG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13926_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LA_1LA0LG_1LD1LA_0LA0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RA_1RA0RG_1RD1RA_0RA0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13926_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LA_1LA0LG_1LD1LA_1LB0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RA_1RA0RG_1RD1RA_1RB0LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13926_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LC_1LA0RD_0LB1LG_1LE1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RC_1RA0LD_0RB1RG_1RE1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13926_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0LF_1LA---_0LB0RG_1LE1RB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0RF_1RA---_0RB0LG_1RE1LB_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13926_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1LC_1LA0RE_0LB0LG_1LE1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1RC_1RA0LE_0RB0RG_1RE1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
