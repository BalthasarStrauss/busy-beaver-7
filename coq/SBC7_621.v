(* SBC7_621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_621_00 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_1RE0LG_1RF0RD_0LB1LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RC_1LE0RG_1LF0LD_0RB1RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_01 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_02 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_03 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LA_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_04 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_05 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_06 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LA1LG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RA1RG_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_07 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LA1RG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RA1LG_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_08 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LG0RA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RG0LA_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_09 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LG0RA_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RG0LA_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_10 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LG1LA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RG1RA_0LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_621_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RC_0LF1LE_0RG0LD_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD1LC_0RF1RE_0LG0RD_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=010 d1a=01 *)
Lemma sbc7_621_13 : ~halts (TM_from_str "1RB---_1LC0RA_1LD1RD_1RF1LE_1LC0LE_0LG0RF_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;1;0] [1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=100 d1a=1 *)
Lemma sbc7_621_14 : ~halts (TM_from_str "1RB---_1LC0RA_1LE0LD_1LC0LB_1RF1LB_0LG0RF_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.
