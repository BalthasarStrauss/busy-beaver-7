(* SBC7_2276.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2276) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2276_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0RD_0LF0RB_1LF1RC_1RG1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2276_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0RD_0LG0RB_1LF1RC_---1LA_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2276_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0RD_1LG0RB_1LF1RC_---1LA_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_2276_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE1LD_0LC1LE_0RF1RA_1RG1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2276_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE1LD_0LC1RA_0RF1LG_1RD1RC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2276_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RF1LD_0RE---_1RG0LB_0LF1LA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=- *)
Lemma sbc7_2276_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RG0LD_1LA0LD_1RF---_0RB0RC_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_2276_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RG0LD_1LA1RB_1RF---_1LA0RC_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2276_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RG0LD_1RE0LA_0RF---_0LA1RG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2276_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_0LE0RE_1RF1LC_1RG0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_2276_10 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_0LE0RE_1RF1LC_1RG0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2276_11 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_1RE0LA_0RB0RG_1LD---_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2276_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_1RE1LF_0RF1LB_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RD_1LE1RF_0LF1RB_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2276_13 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2276_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD0LD_1RE1LG_0RB---_0LD0RC_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LF_0RD0RD_1LE1RG_0LB---_0RD0LC_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
