(* SBC7_6100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6100_00 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD1RE_1LA1RF_0RC1LB_---0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD1LE_1RA1LF_0LC1RB_---0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6100_01 : ~halts (TM_from_str "1RB0RF_0LB0RC_1RD1RG_1LE0RE_1LA0LE_0RC0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6100_02 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0LA_1RE0RF_0RF1RG_1LA0RD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_6100_03 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0LE_0RA0LG_0LF---_1RD1RF_1LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD0RE_0LA0RG_0RF---_1LD1LF_1RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6100_04 : ~halts (TM_from_str "1RB0RF_0LB1LC_1LD0LG_1RE0LA_1LD0RF_1RE0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1RD0RG_1LE0RA_1RD0LF_1LE0LD_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6100_05 : ~halts (TM_from_str "1RB0RF_0LB1LC_1LD0LG_1RE0LA_1LD0RF_1RE0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1RC_1RD0RG_1LE0RA_1RD0LF_1LE0LF_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6100_06 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0LD_0RG1LE_0LC0RA_0RG---_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6100_07 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD---_1LE1RA_0LA1LG_0LD0RB_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6100_08 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD0LD_1LE1RG_0LA0RC_0LD---_0RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_6100_09 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD---_0LD0RE_1RA0LF_1LG1RD_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD---_0RD0LE_1LA0RF_1RG1LD_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6100_10 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD0RF_1RE0LD_1LA0RG_0RE0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6100_11 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD0RG_1LF1LE_1RA0LF_1RA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD0LG_1RF1RE_1LA0RF_1LA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6100_12 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD0RG_1LF1LE_1RA0LF_1RA0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD0LG_1RF1RE_1LA0RF_1LA0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6100_13 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD0RG_1RE0LD_1LA0RB_---1LC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_6100_14 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RG_1LF1LE_0RA0LF_1RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LG_1RF1RE_0LA0RF_1LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.
