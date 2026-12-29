(* SBC7_4386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4386_00 : ~halts (TM_from_str "1RB0LG_0RC1LF_0LD1RE_1RE1RG_0RF0LA_1LC0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_0RD1LE_1LE1LG_0LF0RA_1RC0LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_4386_01 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD---_1LE1RF_1LF1RB_1RA0RE_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4386_02 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD0LB_1LE1RF_1LA0RB_0RE0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4386_03 : ~halts (TM_from_str "1RB0LG_0RC1LF_0RD0RD_1LE1RF_1LA0RB_0RE0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4386_04 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LB0RD_1LE1RF_1LA0RB_0RE0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_05 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RC_1RE0LA_---0RF_1LG0RC_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LC_1LE0RA_---0LF_1RG0LC_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_06 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RD_0LE0RB_1RB1LA_---1RE_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LD_0RE0LB_1LB1RA_---1LE_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_07 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE0RA_1LB1LC_0LA0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE0LA_1RB1RC_0RA0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_08 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE0RA_1LB1LC_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE0LA_1RB1RC_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_09 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE0RA_1LB1LC_0LA1LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE0LA_1RB1RC_0RA1RB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_10 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE1RA_1LB1LC_0LA0RD_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE1LA_1RB1RC_0RA0LD_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_11 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE1RA_1LB1LC_0LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE1LA_1RB1RC_0RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4386_12 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_0LE1RA_1LB1LC_0LA1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_0RE1LA_1RB1RC_0RA1RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_4386_13 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RF_1LE1LA_1RD1LF_0LA0RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LF_1RE1RA_1LD1RF_0RA0LB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4386_14 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RG_1RE0LA_---0RF_1LG0RC_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LG_1LE0RA_---0LF_1RG0LC_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
