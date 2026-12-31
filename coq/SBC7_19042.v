(* SBC7_19042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19042_00 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RE1LD_1LA1LF_1RB1RE_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1LE1RD_1RA1RF_1LB1LE_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_19042_01 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RF1LD_1LE0RA_0LF0LG_1RG1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_0LF1RD_1RE0LA_0RF0RG_1LG1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19042_02 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1LE_0LA1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1RE_0RA1LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19042_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1LE_0LA1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1RE_0RA1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19042_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1RA_0LA1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1LA_0RA1LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19042_05 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1RA_0LA1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1LA_0RA1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19042_06 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RE1LD_0LB1LG_1RF1RA_1LC1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LE1RD_0RB1RG_1LF1LA_1RC1RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19042_07 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RE1LD_0LB1LG_1RF1RA_1LF1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LE1RD_0RB1RG_1LF1LA_1RF1RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19042_08 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LE0LD_0LE0LA_1RF0LB_1RG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RC_1RE0RD_0RE0RA_1LF0RB_1LG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19042_09 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LE0LD_0LE0RD_1RF0LB_0RG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RC_1RE0RD_0RE0LD_1LF0RB_0LG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19042_10 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LE0LD_0LE1RF_1RF0LB_0RG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RC_1RE0RD_0RE1LF_1LF0RB_0LG0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19042_11 : ~halts (TM_from_str "1RB0RE_1LC1LC_1RA0LD_1LB1LG_0LF0RC_1RC---_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RC_1LA0RD_1RB1RG_0RF0LC_1LC---_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1] [1] [1;1;0;1] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19042_12 : ~halts (TM_from_str "1RB0RE_1LC1LD_0LD1RB_0RA1LE_0LF1LG_1RG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_0RD1LB_0LA1RE_0RF1RG_1LG0RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19042_13 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LD1LC_1RA0LF_0RB1RA_0LC0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RD_1RD1RC_1LA0RF_0LB1LA_0RC0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19042_14 : ~halts (TM_from_str "1RB0RE_1LC1LD_1RE1LA_0LB1RC_0LA1RF_0RD0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
