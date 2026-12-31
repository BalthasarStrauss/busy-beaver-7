(* SBC7_17296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17296_00 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17296_01 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_0RA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_0LA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17296_02 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0RD_1RB1LE_0LF0RC_1RA0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17296_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RA0LD_0LE0LB_1RC0LA_---0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17296_04 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RA0LD_0LE0LB_1RC0LA_---0RB_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17296_05 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RA0LD_0LE0LB_1RC0LA_1LC0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17296_06 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RA0LD_0LE0LB_1RC0LA_1RG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17296_07 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RA0LD_0LE0LF_1RC0LA_1LC0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17296_08 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RA0LD_0LE0LF_1RC0LA_1LC0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17296_09 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RG0LD_1RE0LA_1RB---_1RC0RF_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17296_10 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17296_11 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17296_12 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_0LB0RC_---0RA_0RG0RC_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_0RB0LC_---0LA_0LG0LC_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_17296_13 : ~halts (TM_from_str "1RB1RG_1LC0LG_---0LD_1LE1LB_1RF1RA_1RA1LA_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_---0RD_1RE1RB_1LF1LA_1LA1RA_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17296_14 : ~halts (TM_from_str "1RB1RG_1LC0LG_0RD0RD_0RE1RD_1LF1LB_0LA---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_0LD0LD_0LE1LD_1RF1RB_0RA---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
