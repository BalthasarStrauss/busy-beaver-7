(* SBC7_14536.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14536) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14536_00 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14536_01 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RE1LD_1LE0RA_0RF1LB_1RB0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LE1RD_1RE0LA_0LF1RB_1LB0RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14536_02 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE1LB_0LC0LB_0RA---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE1RB_0RC0RB_0LA---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14536_03 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE1LB_0LC0LE_0RA---_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE1RB_0RC0RE_0LA---_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14536_04 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE1LB_0RD0LB_0RA---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE1RB_0LD0RB_0LA---_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14536_05 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RF1LD_1LE1LB_0RD0LB_0RA---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0RG_1LF1RD_1RE1RB_0LD0RB_0LA---_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14536_06 : ~halts (TM_from_str "1RB0RB_0LC0RB_0RE0LD_1LE---_1RF0LB_1LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LB_0LE0RD_1RE---_1LF0RB_1RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14536_07 : ~halts (TM_from_str "1RB0RB_0LC0RB_1LG1RD_0RE0LF_1LF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LB_1RG1LD_0LE0RF_1RF1LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14536_08 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14536_09 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14536_10 : ~halts (TM_from_str "1RB0RB_0LC0RB_1RE1LD_0LE1LG_0RF0LB_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LB_1LE1RD_0RE1RG_0LF0RB_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14536_11 : ~halts (TM_from_str "1RB0RB_0LC0RC_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_14536_12 : ~halts (TM_from_str "1RB0RB_0LC0RC_1LE1RD_1LE---_1RF0LB_0LE0RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14536_13 : ~halts (TM_from_str "1RB0RB_0LC0RC_1LF1RD_0RE0LG_1LA1RE_0LD---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14536_14 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RA1RD_1LE---_0RF1LE_0LC0LG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
