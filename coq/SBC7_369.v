(* SBC7_369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_369_00 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE0RB_1LF1LC_1LA1LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE0LB_1RF1RC_1RA1RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_369_01 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE0RB_1LF1LC_1LA1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE0LB_1RF1RC_1RA1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_369_02 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE0RB_1LF1LC_1LA1RC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE0LB_1RF1RC_1RA1LC_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_369_03 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE0RB_1LF1LC_1LA1RE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE0LB_1RF1RC_1RA1LE_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_369_04 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE0RD_1RB1LF_0LB1LA_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE0LD_1LB1RF_0RB1RA_0RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_369_05 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE1LA_0RF1LC_0LA0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE1RA_0LF1RC_0RA0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_369_06 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE1LA_1RF1LC_0LC0LB_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE1RA_1LF1RC_0RC0RB_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_369_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE1LA_1RF1LC_0RC0LB_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE1RA_1LF1RC_0LC0RB_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_369_08 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RC_0LE0RG_1RB1LF_0LB1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LC_0RE0LG_1LB1RF_0RB1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_369_09 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RC_0LE0RG_1RC1LF_0LB1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LC_0RE0LG_1LC1RF_0RB1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_369_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RC_1LE0LB_1LF0LD_0LA0RC_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LC_1RE0RB_1RF0RD_0RA0LC_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D B (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_369_11 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_369_12 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RF_0LE0RB_1RB1LD_0RD1RD_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_369_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RF_0LE0RB_1RB1LD_0RD1RG_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_369_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RF_0LE0RG_1LB0LC_0RB0RD_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
