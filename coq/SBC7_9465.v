(* SBC7_9465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9465_00 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0RA0LC_0LA0RB_0RE1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9465_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0RA0LC_0LA0RB_0RE1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9465_02 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_0RA0LC_0LA0RB_0RE1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9465_03 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9465_04 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9465_05 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RG_1LA0RA_1LF1LB_0LA0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LG_1RA0LA_1RF1RB_0RA0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9465_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD---_1LA0RG_0RF1LE_0RA0LD_1RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9465_07 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0LE_0LA1RF_1RF0LD_0RB0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9465_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0LE_0LA1RF_1RF0LD_0RB1LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9465_09 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0LE_0LA1RF_1RF0LD_0RB1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9465_10 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0LE_0LA1RF_1RF0LD_0RB1RD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_9465_11 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0LF_1LA0RB_0RC1LE_0LD---_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_9465_12 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RA_0LE0LA_0LF1LD_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LA_0RE0RA_0RF1RD_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_9465_13 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RA_0LE0LA_0LF1LD_1LB0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LA_0RE0RA_0RF1RD_1RB0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_9465_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RA_0LE0LA_0LF1LD_1RC0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LA_0RE0RA_0RF1RD_1LC0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.
