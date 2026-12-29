(* SBC7_2666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_00 : ~halts (TM_from_str "1RB0LD_0RC1LF_0LD1RG_1RE1RF_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2666_01 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LB1RD_0RE1LF_1LF1RA_0LA0LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2666_02 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LC1RA_0RA1LE_0LD1LB_---0LG_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2666_03 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0LF_0LE1RG_1RB1LC_0RA0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0RF_0RE1LG_1LB1RC_0LA0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2666_04 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0LF_0LE1RG_1RB1LC_0RE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0RF_0RE1LG_1LB1RC_0LE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2666_05 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0LG_0LE0LE_0RF1LC_1RA0LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0RG_0RE0RE_0LF1RC_1LA0RA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2666_06 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RD_0LE0LF_1RB1LC_0RA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LD_0RE0RF_1LB1RC_0LA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_07 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RD_0LE1RG_1RF1LC_0RC---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LD_0RE1LG_1LF1RC_0LC---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_08 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_0RF1LC_0LA1LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_0LF1RC_0RA1RB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_09 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_0RF1LC_0LA1RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_0LF1RC_0RA1LB_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_10 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_11 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA0LD_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_12 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_13 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA0RF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA0LF_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2666_14 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
