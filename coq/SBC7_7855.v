(* SBC7_7855.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7855) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_00 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LF_1LE1RC_0LA0RG_0LE0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RF_1RE1LC_0RA0LG_0RE0LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_01 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LF_1LE1RC_0LA0RG_0LE0RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RF_1RE1LC_0RA0LG_0RE0LD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_02 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LF_1LE1RC_0LA1RF_---0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RF_1RE1LC_0RA1LF_---0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7855_03 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1RF_0LE1RC_1LA0RD_0RE0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_04 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RF_1RE0LD_1LA0RB_0RG0RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_05 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RF_1RE0LD_1LA0RB_1RG0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_06 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RF_1RE0LD_1LA0RB_1RG0RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_7855_07 : ~halts (TM_from_str "1RB1LD_0LB1RC_1RD---_1RE0RD_1LF1RA_1RE0LG_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_1LD---_1LE0LD_1RF1LA_1LE0RG_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_08 : ~halts (TM_from_str "1RB1LD_0LC---_0LA1RD_1LE0LB_0LC0RF_1LC1RG_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RA1LD_1RE0RB_0RC0LF_1RC1LG_0LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_7855_09 : ~halts (TM_from_str "1RB1LD_0LC---_0LD1LB_1RE1LG_0RF0LG_0RA0LB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RD1RB_1LE1RG_0LF0RG_0LA0RB_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7855_10 : ~halts (TM_from_str "1RB1LD_0LC---_0LD1LC_1RE1RF_1RD0LC_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7855_11 : ~halts (TM_from_str "1RB1LD_0LC---_0LE0RD_0RC0LB_1RF1LG_0RG0LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0RE0LD_0LC0RB_1LF1RG_0LG0RA_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7855_12 : ~halts (TM_from_str "1RB1LD_0LC---_0LE1LD_1LB0LC_1RE1RF_0RG0RB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7855_13 : ~halts (TM_from_str "1RB1LD_0LC---_0LF0LD_0RE1RC_1RA1RF_1RG1LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7855_14 : ~halts (TM_from_str "1RB1LD_0LC---_0RD1LC_1LF1RE_0RC0LF_0LG0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC---_0LD1RC_1RF1LE_0LC0RF_0RG0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
