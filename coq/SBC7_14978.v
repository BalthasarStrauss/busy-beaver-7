(* SBC7_14978.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14978) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14978_00 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14978_01 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_---0LE_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_---0RE_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14978_02 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14978_03 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE1LA_1RC0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LE1RA_1LC0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14978_04 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_14978_05 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RF1LA_1LG1LE_0LC0LB_0RA0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RD_1LF1RA_1RG1RE_0RC0RB_0LA0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14978_06 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1RC_1RD1RE_0LA1RG_1LB1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14978_07 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RA0LD_1LE0RC_1RA1LG_1RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14978_08 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RA1LD_1LE1LD_0LF0LA_1LG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_0LA1RD_1RE1RD_0RF0RA_1RG1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14978_09 : ~halts (TM_from_str "1RB0RF_0LC1LE_1LE0LD_0RB---_1RA0LF_1LC1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_1RE0RD_0LB---_1LA0RF_1RC1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14978_10 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RA1RD_0LB---_1RF0LG_1LG0RC_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_1LA1LD_0RB---_1LF0RG_1RG0LC_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14978_11 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RD1LC_1RA0LB_1RA0LG_0RG---_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_1LD1RC_1LA0RB_1LA0RG_0LG---_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14978_12 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RD1LC_1RE0LB_1RA0LG_0RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_1LD1RC_1LE0RB_1LA0RG_0LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14978_13 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RE1LD_1LA0RB_0RD0LC_0LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_1LE1RD_1RA0LB_0LD0RC_0RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14978_14 : ~halts (TM_from_str "1RB0RF_0LC1LE_1RE1LD_1LA0RB_0RD0LC_0LG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RE_1LE1RD_1RA0LB_0LD0RC_0RG0RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
