(* SBC7_14903.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14903) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14903_00 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1LE0RC_1RF0LB_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1RE0LC_1LF0RB_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14903_01 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1LE0RC_1RF0LB_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1RE0LC_1LF0RB_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14903_02 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1LE1LE_1RF0LB_0LB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1RE1RE_1LF0RB_0RB1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14903_03 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1LE1LE_1RF0LB_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1RE1RE_1LF0RB_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14903_04 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1RC1LE_1RF0LB_0LB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1LC1RE_1LF0RB_0RB1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14903_05 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1RC1LE_1RF0LB_0LC1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1LC1RE_1LF0RB_0RC1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_14903_06 : ~halts (TM_from_str "1RB0RE_1LC0LD_0LD0LD_1RC1LE_1RF0LB_1RD1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0RD0RD_1LC1RE_1LF0RB_1LD1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_14903_07 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RB1LB_1LE1LG_1LF0RF_1RA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RD_0LB1RB_1RE1RG_1RF0LF_1LA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14903_08 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RE1RD_1RD1LB_1RA1RF_0RG1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14903_09 : ~halts (TM_from_str "1RB0RE_1LC0LE_0LF0LD_1RA1LG_1RB1RF_0RD---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_14903_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA0LD_1RC1LF_1RE1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA0RD_1LC1RF_1LE1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14903_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LE1LD_0RA---_1LG1RF_0RC0LB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RE1RD_0LA---_1RG1LF_0LC0RB_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14903_12 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LB1RD_---0RE_0RC1RA_1RG0LE_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14903_13 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RA1LD_1RA1RB_0LD0RB_---0LG_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14903_14 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RE0LD_1LB---_1RG1RB_0LA1RE_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
