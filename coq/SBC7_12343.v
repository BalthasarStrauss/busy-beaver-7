(* SBC7_12343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC0RC_1LA0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC0LC_1RA0RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12343_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC0RC_1LA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC0LC_1RA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC0RC_1LA0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC0LC_1RA0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC0RC_1LA0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC0LC_1RA0RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC1LE_1LA0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC1RE_1RA0RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC1LE_1LA0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC1RE_1RA0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC1RC_1LA0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC1LC_1RA0RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE0RC_0LC1RC_1LA0LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE0LC_0RC1LC_1RA0RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE1LE_0LC0RC_1LA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE1RE_0RC0LC_1RA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE1LE_0LC0RC_1LA0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE1RE_0RC0LC_1RA0RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE1LF_0LC0RC_1LA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE1RF_0RC0LC_1RA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12343_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE1LF_0LC0RC_1LA0LF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE1RF_0RC0LC_1RA0RF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12343_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE1RF_0LC0RC_1LA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE1LF_0RC0LC_1RA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12343_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE1RF_0LC0RC_1LA0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE1LF_0RC0LC_1RA0RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12343_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF1LD_1LE1RG_0LC0RC_1LA0LE_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF1RD_1RE1LG_0RC0LC_1RA0RE_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.
