(* SBC7_20047.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20047) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20047_00 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20047_01 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RG0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20047_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_---1LD_1RC1LE_1RB1LG_0RA1RF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_---1RD_1LC1RE_1LB1RG_0LA1LF_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20047_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LA1LD_1LE---_1LA0LB_1RG1LF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0RA1RD_1RE---_1RA0RB_1LG1RF_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_20047_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LA1LD_1LE---_1LA0LB_1RG1LF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0RA1RD_1RE---_1RA0RB_1LG1RF_0RG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20047_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LE0LD_0RE0LG_1RE0RB_1RA0LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_20047_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LF1LD_0LE0LG_1LF---_1RC0RA_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0RF1RD_0RE0RG_1RF---_1LC0LA_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20047_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RA0LD_0LE1RC_1RF0LA_0RG---_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat E G A [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20047_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RA0LD_1LE0LG_1LA0LF_0LC0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0LA0RD_1RE0RG_1RA0RF_0RC0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20047_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RA0LD_1LE1LG_1LA0LF_0LC0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0LA0RD_1RE1RG_1RA0RF_0RC0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20047_10 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RA1LD_1RE---_1LG0LF_0LC1LE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0LA1RD_1LE---_1RG0RF_0RC1RE_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20047_11 : ~halts (TM_from_str "1RB1RB_1LC0RF_0RG1LD_1RE---_1LG0LF_0LC1LE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_0LG1RD_1LE---_1RG0RF_0RC1RE_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20047_12 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LA0LD_0RE0LB_1LB---_1RA1RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [1;1;0;1] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20047_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0LC_0LE0LG_1RA0LB_1RA0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD0RC_0RE0RG_1LA0RB_1LA0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20047_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0LC_0LE0LG_1RA0LB_1RA0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD0RC_0RE0RG_1LA0RB_1LA0LA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
