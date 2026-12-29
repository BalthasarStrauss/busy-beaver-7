(* SBC7_4093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4093_00 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LE0LD_1LB0LC_0LF0RA_0RG---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RE0RD_1RB0RC_0RF0LA_0LG---_1LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4093_01 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LE0LD_1LB0LC_1LF0RA_0RE---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RE0RD_1RB0RC_1RF0LA_0LE---_1LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4093_02 : ~halts (TM_from_str "1RB0LF_1LC1LG_0RA0LD_0LE1RD_1LF0RC_0LC0LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0LA0RD_0RE1LD_1RF0LC_0RC0RB_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4093_03 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LA1LD_0LE0RG_0RF0RA_1LE1LC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_1RA1RD_0RE0LG_0LF0LA_1RE1RC_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4093_04 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD1LC_1RE0LB_1LE0RA_0RD---_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_1RD1RC_1LE0RB_1RE0LA_0LD---_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4093_05 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD1LC_1RE0LB_1LE0RA_0RD---_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_1RD1RC_1LE0RB_1RE0LA_0LD---_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_4093_06 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LD1LC_1RE0LB_1LE0RA_0RD---_1RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_1RD1RC_1LE0RB_1RE0LA_0LD---_1LG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_4093_07 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LE0LD_0LB---_0RA0RF_1RC1RE_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_1RE0RD_0RB---_0LA0LF_1LC1LE_0RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4093_08 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RD0LB_---0RE_1RA1RF_0LA1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4093_09 : ~halts (TM_from_str "1RB0LF_1LC1LG_1RD0LB_1RA0RE_1RF---_0LG0RD_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4093_10 : ~halts (TM_from_str "1RB0LF_1LC1RA_---0RD_1RF1RE_0RF0RB_1LG0RA_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_4093_11 : ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1LE0RB_1LA1RD_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_---1RD_1RE0LB_1RA1LD_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_4093_12 : ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1LE0RB_1LA1RD_0LG0RA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LA_---1RD_1RE0LB_1RA1LD_0RG0LA_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_4093_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LA1RD_---0RE_1LC0RG_1LC0LE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4093_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LE0RD_0RG0RC_0LF---_1RD0LG_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
