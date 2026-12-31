(* SBC7_19967.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19967) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19967_00 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD0LB_0RF0RA_1LF1RD_1RA0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19967_01 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RF0LD_1LA0LD_---1RC_0RA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_1LF0RD_1RA0RD_---1LC_0LA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19967_02 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RF0LD_1LA0LD_---1RC_0RA0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_1LF0RD_1RA0RD_---1LC_0LA0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19967_03 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RF0LD_1LA1RF_---1RC_0RA1RG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_1LF0RD_1RA1LF_---1LC_0LA1LG_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19967_04 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LD0LC_1RE1LG_0RA0RA_---1RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0RD0RC_1LE1RG_0LA0LA_---1LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19967_05 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LD0LC_1RE1LG_0RA0RE_---1RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0RD0RC_1LE1RG_0LA0LE_---1LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19967_06 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LD0LC_1RE1LG_0RA0RG_---1RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0RD0RC_1LE1RG_0LA0LG_---1LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19967_07 : ~halts (TM_from_str "1RB1LG_1LC0LF_0RC0LD_0RE1LB_1RD---_1RA0RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0LC0RD_0LE1RB_1LD---_1LA0LF_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19967_08 : ~halts (TM_from_str "1RB1LG_1LC0LF_0RE0LD_0RB1LB_---1RD_1RA0RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_0LE0RD_0LB1RB_---1LD_1LA0LF_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19967_09 : ~halts (TM_from_str "1RB1LG_1LC0LF_1LD0LC_1RE1LG_0RA0RA_---1RD_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1RD0RC_1LE1RG_0LA0LA_---1LD_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19967_10 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RB0LD_1LE1LG_1LB0RA_0LB1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LB0RD_1RE1RG_1RB0LA_0RB1LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_19967_11 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RD0LD_0LE0RA_1LA1LG_0RB0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LD0RD_0RE0LA_1RA1RG_0LB0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G D [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19967_12 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE0LD_1LB0RC_0RF0RE_0LA1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE0RD_1RB0LC_0LF0LE_0RA1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19967_13 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE0LD_1LB0RE_0RF0RE_0LA1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE0RD_1RB0LE_0LF0LE_0RA1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19967_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_---1LD_1RE1RA_0LD0LF_0LC1LE_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_---1RD_1LE1LA_0RD0RF_0RC1RE_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
