(* SBC7_14968.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14968) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14968_00 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LC_0RG1LE_0LF---_1LA0LG_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_01 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RE0LD_1LA---_1RF1RF_1LC1LG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_0LE0RD_1RA---_1LF1LF_1RC1RG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_02 : ~halts (TM_from_str "1RB0RF_0LC0RB_1LE1RD_0RC---_1LA0LF_1LG0LE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1RE1LD_0LC---_1RA0RF_1RG0RE_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14968_03 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE0LG_1RF0LB_1LA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE0RG_1LF0RB_1RA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_04 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE0RB_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE0LB_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_05 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE1LB_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE1RB_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_06 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE1LE_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE1RE_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_07 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE1LF_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE1RF_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_08 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE1LG_1RF0LB_1LA1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE1RG_1LF0RB_1RA1RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_09 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE1LG_1RF0LB_1LA1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE1RG_1LF0RB_1RA1RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14968_10 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE1LG_1RF0LB_1LA1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE1RG_1LF0RB_1RA1RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_11 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RE1LD_0LE1RF_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LE1RD_0RE1LF_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_14968_12 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RF1LD_0LE1RA_0LC1LB_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14968_13 : ~halts (TM_from_str "1RB0RF_0LC0RB_1RG1LD_0LE1LG_1RF0LB_1LA1LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1LG1RD_0RE1RG_1LF0RB_1RA1RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14968_14 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RD1RC_1LE1RA_0LA0RG_0LD---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
