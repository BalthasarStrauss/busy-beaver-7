(* SBC7_3149.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3149) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3149_00 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF1LD_1LE0RE_0LC1RF_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF1RD_1RE0LE_0RC1LF_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3149_01 : ~halts (TM_from_str "1RB0LE_0LC1RA_0LE1LD_1RC1RE_1RF1LB_0RG---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3149_02 : ~halts (TM_from_str "1RB0LE_0LC1RA_0LE1RD_1LB1RE_1RF1LB_0RG---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3149_03 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD0RB_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_3149_04 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD0RD_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3149_05 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD1LB_0LE0RF_1RF1LB_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3149_06 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RD1RD_0LE0RF_1RF1LB_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3149_07 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RE0RD_1RC1RA_1LF0RA_1LA1LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3149_08 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RE0RD_1RC1RG_1LF0RA_1LA0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3149_09 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RE0RD_1RC1RG_1LF0RA_1LA0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3149_10 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RE0RD_1RC1RG_1LF0RA_1LA1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3149_11 : ~halts (TM_from_str "1RB0LE_0LC1RA_0RF1RD_1LB1RC_1RG1LB_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3149_12 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LD0RD_1RE1LF_0RB1LF_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RD0LD_1LE1RF_0LB1RF_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3149_13 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LD0RD_1RE1RF_0RB1LG_---1LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RD0LD_1LE1LF_0LB1RG_---1RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3149_14 : ~halts (TM_from_str "1RB0LE_0LC1RA_1LE0RD_1RE---_0RB1LF_0LG0LD_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1RE0LD_1LE---_0LB1RF_0RG0RD_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
