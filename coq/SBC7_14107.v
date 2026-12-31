(* SBC7_14107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14107_00 : ~halts (TM_from_str "1RB0LF_0LC---_1RG1RD_0RE0RB_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_1LG1LD_0LE0LB_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14107_01 : ~halts (TM_from_str "1RB0LF_0LC0LA_0RA1LD_0RE---_1LF0RF_0LG0LC_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RA_0LA1RD_0LE---_1RF0LF_0RG0RC_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14107_02 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LF1LD_0RE---_0RC0RF_0LG1RB_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RA_1RF1RD_0LE---_0LC0LF_0RG1LB_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14107_03 : ~halts (TM_from_str "1RB0LF_0LC0LA_1RE0RD_1LB---_1RF1RD_0LE0RG_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_04 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LA0RD_1RE0LC_1LA1RG_1LD---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RC_0RA0LD_1LE0RC_1RA1LG_1RD---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_05 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LA0RD_1RE0RG_1LA0RG_1LD---_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RC_0RA0LD_1LE0LG_1RA0LG_1RD---_1RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_06 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LA0RD_1RE0RG_1LA1RG_1LD---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RC_0RA0LD_1LE0LG_1RA1LG_1RD---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_07 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LA0RD_1RE1LB_1LA0RD_1LG---_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RC_0RA0LD_1LE1RB_1RA0LD_1RG---_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14107_08 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LA0RD_1RE1LB_1LA0RD_1LG---_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RC_0RA0LD_1LE1RB_1RA0LD_1RG---_1LE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_09 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LA0RD_1RE1RG_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RC_0RA0LD_1LE1LG_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_10 : ~halts (TM_from_str "1RB0LF_0LC0LC_0LA0RD_1RE1RG_1LA1RG_1LD---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RC_0RA0LD_1LE1LG_1RA1LG_1RD---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_11 : ~halts (TM_from_str "1RB0LF_0LC0LD_0LA0RD_1RE0RG_1LA1RB_1LD---_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RD_0RA0LD_1LE0LG_1RA1LB_1RD---_1RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_12 : ~halts (TM_from_str "1RB0LF_0LC0LD_0LA0RD_1RE1RF_1LA1RB_1LD1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RD_0RA0LD_1LE1LF_1RA1LB_1RD1RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14107_13 : ~halts (TM_from_str "1RB0LF_0LC0LD_0LA0RD_1RE1RF_1LA1RB_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RD_0RA0LD_1LE1LF_1RA1LB_1RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14107_14 : ~halts (TM_from_str "1RB0LF_0LC0LD_0LA1RD_0RE0RG_1LC1RA_0RE1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
