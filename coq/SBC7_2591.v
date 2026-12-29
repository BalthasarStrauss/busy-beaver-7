(* SBC7_2591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_00 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_0RF1LC_0LA1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_0LF1RC_0RA1RB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_01 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_0RF1LC_0LA1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_0LF1RC_0RA1LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_02 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_03 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LA0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RA0LD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_04 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RA0LF_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_05 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LA0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RA0LF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_06 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LA1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RA1LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_07 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LA1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RA1LB_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_08 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE0LD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_09 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE0LD_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_10 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE0LF_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_11 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE0RF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE0LF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_12 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE1LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE1RB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2591_13 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE1LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2591_14 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0RF_0LE0RG_1RB1LC_0LE1RB_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0LF_0RE0LG_1LB1RC_0RE1LB_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
