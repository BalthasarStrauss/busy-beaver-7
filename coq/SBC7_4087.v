(* SBC7_4087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4087_00 : ~halts (TM_from_str "1RB0LF_1LC1LA_1LE0RD_1LG1LE_1RF---_0RD0LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1RE0LD_1RG1RE_1LF---_0LD0RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_4087_01 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD1LB_0RE0LE_1LF0RC_1LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD1RB_0LE0RE_1RF0LC_1RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4087_02 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD1LC_0RE0LE_1LF0RC_1LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD1RC_0LE0RE_1RF0LC_1RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_4087_03 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD1RD_0RE0LE_1LF0RC_1LG---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD1LD_0LE0RE_1RF0LC_1RG---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4087_04 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RF1LD_0LE---_0RC0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LF1RD_0RE---_0LC0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4087_05 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RF1LD_0LE---_0RC0RC_1LG1RE_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LF1RD_0RE---_0LC0LC_1RG1LE_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4087_06 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RF1LD_0LE---_0RC0RD_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LF1RD_0RE---_0LC0LD_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4087_07 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RF1LD_0LE---_1LF0RC_1LG1RE_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RA_1LF1RD_0RE---_1RF0LC_1RG1LE_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4087_08 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LA1LD_1LE0RB_0LF0LB_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_0RA1RD_1RE0LB_0RF0RB_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4087_09 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LA1LD_1LE1LC_0LF0LB_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_0RA1RD_1RE1RC_0RF0RB_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4087_10 : ~halts (TM_from_str "1RB0LF_1LC1LB_0LA1LD_1LE1LG_0LF0LB_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_0RA1RD_1RE1RG_0RF0RB_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4087_11 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LD1LC_0LE0LB_0LF0RF_1RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1RD1RC_0RE0RB_0RF0LF_1LG---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4087_12 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LD1LC_0LE0LB_1LF1RG_0RE---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1RD1RC_0RE0RB_1RF1LG_0LE---_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4087_13 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LD1LC_1RE0LG_1LE0RA_0RD---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1RD1RC_1LE0RG_1RE0LA_0LD---_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4087_14 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LF0LD_0RE---_1LC0RF_1RG0LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RB_1RF0RD_0LE---_1RC0LF_1LG0RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
