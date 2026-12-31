(* SBC7_13322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA0LF_1RB0RF_0RD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA0RF_1LB0LF_0LD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA0LG_1RB0RF_0LC1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA0RG_1LB0LF_0RC1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA1LG_0LG0RF_0LC1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA1RG_0RG0LF_0RC1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA1LG_0LG0RF_0LD1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA1RG_0RG0LF_0RD1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA1RG_1RB1LF_0LD0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA1LG_1LB1RF_0RD0LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13322_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1RC0RA_1RF1RE_0RG0RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13322_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RB0LF_0LG1RD_1LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LB0RF_0RG1LD_1RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13322_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA1RF_1RD0RG_0LB0RD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA---_1RB1RF_0LB1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA---_1LB1LF_0RB1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA---_1RB1RF_0RF1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA---_1LB1LF_0LF1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0LD_0LG0RF_0LD1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA0RD_0RG0LF_0RD1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0LD_0LG0RF_1RC1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA0RD_0RG0LF_1LC1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0LD_0LG1RF_1LB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA0RD_0RG1LF_1RB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA0RF_0LG0RF_0LD1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA0LF_0RG0LF_0RD1RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13322_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_1LA1RG_1RB1RF_0LB0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE1RD_1RA1LG_1LB1LF_0RB0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
