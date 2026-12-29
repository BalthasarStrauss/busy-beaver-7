(* SBC7_4437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4437_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LD_0RE1LF_1RF1RC_0RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4437_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RB_1LE0RC_0LF0RA_1LB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LB_1RE0LC_0RF0LA_1RB1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4437_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RB_1LE0RC_0LF1RA_1LB1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LB_1RE0LC_0RF1LA_1RB1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4437_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_0LF1LE_0RB0LC_0RA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_0RF1RE_0LB0RC_0LA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4437_04 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_0LF1LE_0RB0LC_0RA---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_0RF1RE_0LB0RC_0LA---_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4437_05 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_0LF1LE_0RB0LC_0RA---_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_0RF1RE_0LB0RC_0LA---_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4437_06 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_1LF1LE_0RB0LC_1RA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_1RF1RE_0LB0RC_1LA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4437_07 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_1RB1LE_0RB0LF_1LA---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_1LB1RE_0LB0RF_1RA---_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4437_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_1RB1LE_0RB0LF_1LA---_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_1LB1RE_0LB0RF_1RA---_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4437_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1RD_1RB1LE_0RB0LF_1LA---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1LD_1LB1RE_0LB0RF_1RA---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_4437_10 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LB1LA_0RF0RE_0LD1RD_1RA---_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_4437_11 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LB1LA_0RF0RE_0LD1RD_1RA---_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=00 d1a=01 *)
Lemma sbc7_4437_12 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LB1LA_0RF0RE_0LD1RD_1RA---_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4437_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LD1RC_1RB1LE_0LF0LC_0LA0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RD1LC_1LB1RE_0RF0RC_0RA0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4437_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LD1RC_1RB1LE_0LF0LC_0LA0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_1RD1LC_1LB1RE_0RF0RC_0RA0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
