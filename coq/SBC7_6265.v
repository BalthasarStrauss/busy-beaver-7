(* SBC7_6265.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6265) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6265_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_1LE1LD_1RA1LC_0LA1RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6265_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0LE0LF_0RA---_0LG0RE_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0RE0RF_0LA---_0RG0LE_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG0LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RA_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LA_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RA_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LA_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RA_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LD_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RD_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LD_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RD_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RE0LA_---1LA_1RG1LD_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LE0RA_---1RA_1LG1RD_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1LF_0RF1LG_0LC1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1RF_0LF1RG_0RC1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_10 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1LF_1RB1LG_0LC1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1RF_1LB1RG_0RC1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1LF_1RB1LG_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1RF_1LB1RG_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6265_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1LF_1RF1LG_0LC1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1RF_1LF1RG_0RC1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6265_13 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RA_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_6265_14 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1RE0LA_---0RA_1RG1LA_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1LE0RA_---0LA_1LG1RA_0LD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
