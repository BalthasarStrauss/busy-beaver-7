(* SBC7_6407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6407_00 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD0RA_1LF0LE_0LD0LD_0LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD0LA_1RF0RE_0RD0RD_0RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6407_01 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD0RA_1LF0LE_1RG0LD_0LA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD0LA_1RF0RE_1LG0RD_0RA0RG_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6407_02 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD0RA_1RG0LE_1LF0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD0LA_1LG0RE_1RF0RE_0RA0RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6407_03 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RE_0LE0RB_1RF1RC_0RC1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6407_04 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LB_1RE---_1RF1LE_1LG1RA_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6407_05 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LB_1RE---_1RF1LE_1LG1RA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6407_06 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LB_1RE---_1RF1LE_1LG1RA_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6407_07 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LB_1RE---_1RF1LE_1LG1RA_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6407_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LE_0LB---_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6407_09 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LE_0LC---_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6407_10 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LE_1LB---_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6407_11 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LE_1LC---_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6407_12 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LE_1LC0RG_0RF1RB_0RD0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6407_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD1LE_1LE---_1RG0LF_0RG1RA_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6407_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB---_0LE1LD_1RE1RA_1LG0RE_0LG1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
