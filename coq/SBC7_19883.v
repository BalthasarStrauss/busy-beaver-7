(* SBC7_19883.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19883) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19883_00 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RA1LD_1LE0LG_1RB0RD_0LC1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LA1RD_1RE0RG_1LB0LD_0RC1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19883_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_1LE1LA_0RA0LC_0RD---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LG0RD_1RE1RA_0LA0RC_0LD---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19883_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_0RG0LD_1LE1LA_0RA0LC_1RB---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_0LG0RD_1RE1RA_0LA0RC_1LB---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19883_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_0LE0LG_0LF---_0RF0LC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_0RE0RG_0RF---_0LF0RC_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19883_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_0LE0LG_1LB1LB_---0LC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_0RE0RG_1RB1RB_---0RC_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19883_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_0RE0LG_1LD1LB_---0LC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_0LE0RG_1RD1RB_---0RC_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19883_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_1LE0LG_1LB1LB_---0LC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_1RE0RG_1RB1RB_---0RC_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19883_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RA1LD_1RE0LG_1LB1LB_---0LC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LB_1LA1RD_1LE0RG_1RB1RB_---0RC_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19883_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE---_1RD0RF_1RA0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE---_1LD0LF_1LA0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19883_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE---_1RF0RF_1RA0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE---_1LF0LF_1LA0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19883_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE---_1RG0RF_1RA0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE---_1LG0LF_1LA0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19883_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LD1LA_0LE0LA_1LG0RF_1RA0LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0RD1RA_0RE0RA_1RG0LF_1LA0RD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19883_12 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_0LF0LG_1RG1RD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_0RF0RG_1LG1LD_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19883_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RA0LD_1LE---_0LF0LG_1RG1RD_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LA0RD_1RE---_0RF0RG_1LG1LD_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19883_14 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_0LA0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_0RA0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
