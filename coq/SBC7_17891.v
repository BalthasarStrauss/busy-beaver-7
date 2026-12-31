(* SBC7_17891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17891_00 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RF1LD_0LE---_0LF1LC_1LB0LB_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LG_1LF1RD_0RE---_0RF1RC_1RB0RB_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17891_01 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_1RE1LF_0RA0LB_1LC1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LE_1LE1RF_0LA0RB_1RC1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17891_02 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RE_1RE1LF_0RA0LB_1LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LE_1LE1RF_0LA0RB_1RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17891_03 : ~halts (TM_from_str "1RB0RC_1LB0LC_0LD1RF_0RE1LG_1LA---_0RA0LB_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_0RD1LF_0LE1RG_1RA---_0LA0RB_1RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17891_04 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LE_0RB0RA_1LF1RB_1LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RE_0LB0LA_1RF1LB_1RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17891_05 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD1RF_0RE0LF_---1RA_1LF1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD1LF_0LE0RF_---1LA_1RF1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17891_06 : ~halts (TM_from_str "1RB0RC_1LB0RA_1RD1RD_1LE0LG_1RD0LF_0LG---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB0LA_1LD1LD_1RE0RG_1LD0RF_0RG---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G F [0] [0] [0;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17891_07 : ~halts (TM_from_str "1RB0RC_1LB1LC_1RD---_1LG0RE_0LG1LF_0LA0LE_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RB1RC_1LD---_1RG0LE_0RG1RF_0RA0RE_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111111 d1a=111 *)
Lemma sbc7_17891_08 : ~halts (TM_from_str "1RB0RC_1LC---_0LE0RD_1LF1LC_1RF0LF_0RG1LD_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0RE0LD_1RF1RC_1LF0RF_0LG1RD_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17891_09 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1LB_1LG0RE_0LG1LF_0LA0LE_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD1RB_1RG0LE_0RG1RF_0RA0RE_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17891_10 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LB_1LC1LB_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RB_1RC1RB_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17891_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RF0LD_1LE1LB_1LC1LE_0LG0RA_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LF0RD_1RE1RB_1RC1RE_0RG0LA_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17891_12 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LE0LD_0LC---_1RF1LF_0LG0RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1RE0RD_0RC---_1LF1RF_0RG0LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17891_13 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LG0LD_0RE---_0LF0RG_0LC0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RA_1RG0RD_0LE---_0RF0LG_0RC0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17891_14 : ~halts (TM_from_str "1RB0RC_1LC0LD_0RB1LB_1LA1LE_1RF---_1RC0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RD_0LB1RB_1RA1RE_1LF---_1LC0LG_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
