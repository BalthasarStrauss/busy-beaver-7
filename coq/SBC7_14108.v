(* SBC7_14108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14108_00 : ~halts (TM_from_str "1RB0LF_0LC0LD_1RC0RD_0LE1LB_0RF1LA_1RG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RD_1LC0LD_0RE1RB_0LF1RA_1LG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14108_01 : ~halts (TM_from_str "1RB0LF_0LC0LD_1RE1LD_1LE1RA_0RA1LF_0LC0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RD_1LE1RD_1RE1LA_0LA1RF_0RC0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14108_02 : ~halts (TM_from_str "1RB0LF_0LC0LD_1RE1LD_1LE1RA_0RA1LG_0LC0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RD_1LE1RD_1RE1LA_0LA1RG_0RC0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_03 : ~halts (TM_from_str "1RB0LF_0LC0LD_1RF1RD_0RE0LG_1LE1RA_0RA0LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_04 : ~halts (TM_from_str "1RB0LF_0LC0LE_0LA0RD_1RE0LC_1LA1RG_1LD---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RE_0RA0LD_1LE0RC_1RA1LG_1RD---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14108_05 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RE0RD_0RC---_1LA1RA_1LG1RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14108_06 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RE0RD_0RC---_1LA1RA_1LG1RG_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14108_07 : ~halts (TM_from_str "1RB0LF_0LC0LE_1RE0RD_0RC---_1LA1RA_1LG1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_08 : ~halts (TM_from_str "1RB0LF_0LC0LF_---0RD_1RE0LG_1LB0LG_1LD0RE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_---0LD_1LE0RG_1RB0RG_1RD0LE_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_09 : ~halts (TM_from_str "1RB0LF_0LC0LF_---0RD_1RE0LG_1LB1RB_1LD0RE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_---0LD_1LE0RG_1RB1LB_1RD0LE_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_10 : ~halts (TM_from_str "1RB0LF_0LC0LF_---0RD_1RE0LG_1LB1RB_1LD0RE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_---0LD_1LE0RG_1RB1LB_1RD0LE_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_11 : ~halts (TM_from_str "1RB0LF_0LC0LF_---0RD_1RE0LG_1LB1RB_1LD0RE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_---0LD_1LE0RG_1RB1LB_1RD0LE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_12 : ~halts (TM_from_str "1RB0LF_0LC0LF_---0RD_1RE0LG_1LB1RB_1LD0RE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_---0LD_1LE0RG_1RB1LB_1RD0LE_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_13 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LA0RD_1RE0LC_1LB0RG_1LD---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RA0LD_1LE0RC_1RB0LG_1RD---_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14108_14 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LA0RD_1RE0LC_1LB1RG_1LD---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RA0LD_1LE0RC_1RB1LG_1RD---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
