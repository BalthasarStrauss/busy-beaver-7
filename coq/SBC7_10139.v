(* SBC7_10139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10139_00 : ~halts (TM_from_str "1RB1LG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0LG_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0RG_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10139_01 : ~halts (TM_from_str "1RB1LG_0LC0LE_1LF1LD_1LE1RG_0LB---_0RD0RD_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_1RF1RD_1RE1LG_0RB---_0LD0LD_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10139_02 : ~halts (TM_from_str "1RB1LG_0LC0LE_1RA0LD_1LB1LC_0LF0RF_0RC---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_1LA0RD_1RB1RC_0RF0LF_0LC---_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10139_03 : ~halts (TM_from_str "1RB1LG_0LC0LE_1RA0LD_1LB1LC_1RA0RF_0RE---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_1LA0RD_1RB1RC_1LA0LF_0LE---_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_10139_04 : ~halts (TM_from_str "1RB1LG_0LC0LE_1RB0RD_1RE---_1LF0RC_0LG1RA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RE_1LB0LD_1LE---_1RF0LC_0RG1LA_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_10139_05 : ~halts (TM_from_str "1RB1LG_0LC0LE_1RB1RD_1RE---_1LF0RC_1RF1RA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10139_06 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LA1RD_0RE0LB_1LF0RC_0LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RA1LD_0LE0RB_1RF0LC_0RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10139_07 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LA1RD_0RE0LB_1LF0RC_0LA---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RA1LD_0LE0RB_1RF0LC_0RA---_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10139_08 : ~halts (TM_from_str "1RB1LG_0LC0LF_0LE0LD_1LB1LC_0RF---_1RA0RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0RE0RD_1RB1RC_0LF---_1LA0LE_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_10139_09 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD0RB_1RE0LE_0RF0RC_0LG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD0LB_1LE0RE_0LF0LC_0RG1RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_10139_10 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD0RB_1RE0LG_0RF0RC_0LG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD0LB_1LE0RG_0LF0LC_0RG1RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_10139_11 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD0RD_1RE0LE_0RF0RC_0LG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD0LD_1LE0RE_0LF0LC_0RG1RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_10139_12 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD0RD_1RE0LG_0RF0RC_0LG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD0LD_1LE0RG_0LF0LC_0RG1RB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10139_13 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA0RF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA0LF_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10139_14 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RD1RD_0RE---_1LF0RF_0LA1LB_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0RF_0LD1LD_0LE---_1RF0LF_0RA1RB_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
