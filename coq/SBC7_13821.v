(* SBC7_13821.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13821) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD1LA_0RE---_1LF1RG_0LG0RA_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_13821_01 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD1LA_1RE1LG_1LF0RF_0RB1RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD1LB_0RE---_1LG1RF_0RB1RE_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_03 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD1LB_0RE0LA_1LB1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD1LD_0RE---_1LG1RF_0RB1RE_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13821_05 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD1RD_0RE---_1LF1RG_0LG0RA_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_13821_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RE1LD_1RC1LA_1RF0RF_0RG---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_07 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RG0LD_0LE1LF_1RF1LB_0RB---_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1LG0RD_0RE1RF_1LF1RB_0LB---_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13821_08 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LD0RB_1LA1RB_1RF0LB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0RD0LB_1RA1LB_1LF0RB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13821_09 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LD1RC_1LA0LD_1RF0LB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0RD1LC_1RA0RD_1LF0RB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13821_10 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LD1RC_1LA0RB_1RF0LB_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0RD1LC_1RA0LB_1LF0RB_0LG---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_13821_11 : ~halts (TM_from_str "1RB0LE_0LC0RE_0LE0LD_1RE0LC_1LD0RF_0RG0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0RE0RD_1LE0RC_1RD0LF_0LG0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [0] [1] [0] [1;0;0;1;0] [0;0;0;1;0] [1;1;0;0;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_12 : ~halts (TM_from_str "1RB0LE_0LC0RE_0RG1LD_0RA---_0LF1LC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0LG1RD_0LA---_0RF1RC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_13 : ~halts (TM_from_str "1RB0LE_0LC0RE_0RG1LD_0RA---_0LF1RG_1RG1LB_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0LG1RD_0LA---_0RF1LG_1LG1RB_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13821_14 : ~halts (TM_from_str "1RB0LE_0LC0RE_0RG1RD_0LA---_0LF1LC_1RC1LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LE_0LG1LD_0RA---_0RF1RC_1LC1RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
