(* SBC7_5815.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5815) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5815_00 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RF_1RE1LG_1LC---_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5815_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RG_0RE1LF_1LA---_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5815_02 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RG_0RE1LF_1LA---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_5815_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RG_1LE0RB_0LA0LF_0LD1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5815_04 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RG_1RE1LF_0LD---_0LA0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5815_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_1RD1RG_1RE1LF_0LD---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5815_06 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5815_07 : ~halts (TM_from_str "1RB0RE_0RC0LE_0LD---_1RE0RG_0RF1LG_1LG1RD_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5815_08 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD---_1LA0RG_0RD1LF_1RD1LA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5815_09 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD---_1LA0RG_0RD1LF_1RD1LA_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_5815_10 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RA_1LE---_0LG0LF_1LE1LC_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LA_1RE---_0RG0RF_1RE1RC_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_5815_11 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RA_1LE---_0LG0LF_1LE1RE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LA_1RE---_0RG0RF_1RE1LE_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_5815_12 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RA_1LE1LG_0LF0LD_1RB1LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LA_1RE1RG_0RF0RD_1LB1RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_5815_13 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RA_1LE1LG_0LF0LD_1RB1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LA_1RE1RG_0RF0RD_1LB1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_5815_14 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RA_1LE1LG_0LF0LD_1RB1LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LA_1RE1RG_0RF0RD_1LB1RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
