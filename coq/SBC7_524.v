(* SBC7_524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_524_00 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RA_1RE0LG_0LF1LA_1RG0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_524_01 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RA_1RE1LD_0LF0LG_0RA1LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_524_02 : ~halts (TM_from_str "1RB---_0RC1RB_0RD0RA_1RE1RE_0LF1LA_1RG0LG_1LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LC0LD_0RE1RE_1LF0LC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC0RD_0LE1LE_1RF0RC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RA_0LG0LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LA_0RG0RC_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RA_0LG0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LA_0RG0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RA_1LG0LC_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LA_1RG0RC_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_524_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RA_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LA_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RB_1LG0LC_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LB_1RG0RC_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_524_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RB_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LB_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RD_0LG0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LD_0RG0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RD_1LG0LC_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LD_1RG0RC_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_524_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_0RA0RD_1LG0LG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_0LA0LD_1RG0RG_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_0LG0LC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_0RG0RC_0LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_524_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_0LG0LC_0RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_0RG0RC_0LE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
