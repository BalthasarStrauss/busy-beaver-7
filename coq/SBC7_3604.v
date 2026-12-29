(* SBC7_3604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3604_00 : ~halts (TM_from_str "1RB0LE_1LC1LA_1LG0RD_1LF1RE_0RD0LF_0LB1RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_1RG0LD_1RF1LE_0LD0RF_0RB1LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3604_01 : ~halts (TM_from_str "1RB0LE_1LC1LA_1LG0RD_1LF1RE_0RD0LF_0LB1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_1RG0LD_1RF1LE_0LD0RF_0RB1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3604_02 : ~halts (TM_from_str "1RB0LE_1LC1LA_1LG1LD_1RE1LA_0RC0LF_0LB0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_1RG1RD_1LE1RA_0LC0RF_0RB0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3604_03 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RE0RD_1LF1RE_0RD0LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_1LE0LD_1RF1LE_0LD0RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3604_04 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB0RA_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB0LA_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3604_05 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB0RA_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB0LA_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3604_06 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB0RD_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB0LD_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3604_07 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB0RD_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB0LD_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_3604_08 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1LD_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1RD_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_3604_09 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1LD_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1RD_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3604_10 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1RA_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1LA_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3604_11 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1RA_0LF0RF_1RG---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1LA_0RF0LF_1LG---_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3604_12 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1RA_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1LA_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3604_13 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1RD_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1LD_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_3604_14 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1RD_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1LD_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.
