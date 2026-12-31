(* SBC7_17847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17847_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RA0LD_0LE---_1LF0RC_1RG0LB_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LA0RD_0RE---_1RF0LC_1LG0RB_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17847_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_0LB0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_0RB0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17847_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF0LD_0LE---_1LA0LC_0LB0RA_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF0RD_0RE---_1RA0RC_0RB0LA_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17847_03 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RF1LD_0LE---_1LA0LE_1RB0RG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LC_0LF1RD_0RE---_1RA0RE_1LB0LG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17847_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_1RB0RE_1RF0LE_0LB---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_1LB0LE_1LF0RE_0RB---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_17847_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LE1LA_0LG0RE_1RF0LB_1RB0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RE1RA_0RG0LE_1LF0RB_1LB0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF0RC_0RA0LD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF0LC_0LA0RD_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LB0LD_1LA---_0LF1LC_0RA0LD_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RB0RD_1RA---_0RF1RC_0LA0RD_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17847_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LC_1LA0RE_0RF0RF_1RB0LA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0RD0RC_1RA0LE_0LF0LF_1LB0RA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D E [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RA0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LA0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_0RG0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_0LG0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17847_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RA0LD_1LA---_0LF1LE_1RE0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LA0RD_1RA---_0RF1RE_1LE0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
