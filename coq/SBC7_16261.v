(* SBC7_16261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16261_00 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LA1RD_0RB0LC_0LD1RG_0RG---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RA1LD_0LB0RC_0RD1LG_0LG---_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_16261_01 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LE1RD_0RB0RC_1RD0LF_0RA1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [0;1] [1] [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_02 : ~halts (TM_from_str "1RB1LE_1LC0LF_0LF1RD_---0RE_1LF1LG_0LA0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0RF1LD_---0LE_1RF1RG_0RA0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_03 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RA0LD_1LE0RA_1LF0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_0LA0RD_1RE0LA_1RF0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16261_04 : ~halts (TM_from_str "1RB1LE_1LC0LF_1LA0RD_1RC1LD_1LB---_1LB1LG_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RF_1RA0LD_1LC1RD_1RB---_1RB1RG_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_05 : ~halts (TM_from_str "1RB1LE_1LC0LG_---1RD_---0RE_1LF1LA_0LA0RB_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---1LD_---0LE_1RF1RA_0RA0LB_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_06 : ~halts (TM_from_str "1RB1LE_1LC0LG_---1RD_1RB0RE_1LF1LA_0LA0RB_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---1LD_1LB0LE_1RF1RA_0RA0LB_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_07 : ~halts (TM_from_str "1RB1LE_1LC0LG_---1RD_1RB0RE_1LF1LD_0LA0RB_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_---1LD_1LB0LE_1RF1RD_0RA0LB_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_08 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RB_0LF0RB_0RB0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LB_0RF0LB_0LB0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_09 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RB_0LF1LA_0RB0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LB_0RF1RA_0LB0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16261_10 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RB_0LF1LF_0RB0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LB_0RF1RF_0LB0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_11 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RB_0LF1RB_0RB0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LB_0RF1LB_0LB0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16261_12 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RE_0LF0LG_0RB0LC_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LE_0RF0RG_0LB0RC_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_13 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RE_0LF1RB_0RB0LC_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LE_0RF1LB_0LB0RC_0LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16261_14 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_---0RE_0LF1RB_0RG0LC_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_---0LE_0RF1LB_0LG0RC_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
