(* SBC7_15370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_15370_00 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LC_1RB1LE_0LG0LF_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RC_1LB1RE_0RG0RF_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15370_01 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LE_0LF1LE_0LG0LC_0RA---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RE_0RF1RE_0RG0RC_0LA---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15370_02 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LE_0LF1LE_0LG0LC_0RA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RE_0RF1RE_0RG0RC_0LA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15370_03 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0LE_0LF1LE_0LG0LC_1RE---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD0RE_0RF1RE_0RG0RC_1LE---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_15370_04 : ~halts (TM_from_str "1RB1LB_1RC0RD_1RD1LD_0RE0LG_1LF0RA_0LC---_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15370_05 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD1LE_0LC0RA_0RD1LF_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15370_06 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD---_1LE1RG_0LB0RG_0LD0RC_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15370_07 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0LB_1LE1RG_0LB0RA_0LD0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15370_08 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0LB_1LE1RG_0LB1RC_0LD0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15370_09 : ~halts (TM_from_str "1RB1LB_1RC0RF_0RD0LD_1LE1RG_0LB0RC_0LD0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15370_10 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RE_0LG1LA_1LA0LC_0RC1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15370_11 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RG_0LA1RE_---0RC_0LB0LC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_15370_12 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RG_0LA1RE_---0RC_1LD0LC_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15370_13 : ~halts (TM_from_str "1RB1LB_1RC0RG_0RD---_1RE1RF_1LD1LF_1RA0LB_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15370_14 : ~halts (TM_from_str "1RB1LB_1RC0RG_0RD0LF_1RE0RA_1LC0RA_1LD0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
