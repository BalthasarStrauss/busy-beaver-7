(* SBC7_4414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4414_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_---0LD_1RE1LB_1RF0LC_1LF1RB_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_---0RD_1LE1RB_1LF0RC_1RF1LB_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4414_01 : ~halts (TM_from_str "1RB0LG_1LC0RA_---1RD_0RF1LE_1RA0LF_1LD1LA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_---1LD_0LF1RE_1LA0RF_1RD1RA_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4414_02 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD0LC_1LE0LA_0RF0LG_1LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RD0RC_1RE0RA_0LF0RG_1RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_4414_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD0LC_1LE0LA_0RF0RF_1LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RD0RC_1RE0RA_0LF0LF_1RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4414_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD0LD_1LE0RE_1RF0LC_0LE1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RD0RD_1RE0LE_1LF0RC_0RE1LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4414_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE1RD_1LE0LC_0RA0LF_1LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE1LD_1RE0RC_0LA0RF_1RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4414_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE1RD_1LE0LC_0RA0LF_1LD1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE1LD_1RE0RC_0LA0RF_1RD1RA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4414_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LG1RD_1LE1RD_1LB1LF_1LE0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RG1LD_1RE1LD_1RB1RF_1RE0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4414_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE---_1RB0LF_0LC0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE---_1LB0RF_0RC0LA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4414_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE---_1RB0LF_0LC0RG_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE---_1LB0RF_0RC0LG_1RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4414_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE---_1RB0LF_0LC0RG_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE---_1LB0RF_0RC0LG_1RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4414_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE---_1RB0LF_0LC1RC_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE---_1LB0RF_0RC1LC_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4414_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE0LG_0LC0LF_0LC1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE0RG_0RC0RF_0RC1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4414_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE0LG_1LF0LF_0LC1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE0RG_1RF0RF_0RC1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4414_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE0LG_1LF0LF_0LC1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE0RG_1RF0RF_0RC1LB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
