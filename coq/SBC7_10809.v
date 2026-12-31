(* SBC7_10809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_00 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RC1LG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LC1RG_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_01 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RC1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LC1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_02 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RC1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LC1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_03 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RC1LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LC1RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_04 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RC1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LC1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_05 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RC1LG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LC1RG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_06 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RG1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LG1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_07 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_0LA1LE_1LF---_1RG1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_0RA1RE_1RF---_1LG1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_08 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LE1LD_1RC1LF_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RE1RD_1LC1RF_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_09 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LE1LD_1RC1LF_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RE1RD_1LC1RF_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_10 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LE1LD_1RC1LF_0LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RE1RD_1LC1RF_0RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10809_11 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LE1LD_1RC1LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RE1RD_1LC1RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_12 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF0LE_0RC---_1RC1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF0RE_0LC---_1LC1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10809_13 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF0LE_0RC---_1RC1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF0RE_0LC---_1LC1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10809_14 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0RA_1LF0LE_0RC---_1RC1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0LA_1RF0RE_0LC---_1LC1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
