(* SBC7_6159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6159_00 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RE1LD_1LB0RB_0RD0LF_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1LE1RD_1RB0LB_0LD0RF_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6159_01 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RE1LD_1LB0RB_0RD1LA_0LC0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1LE1RD_1RB0LB_0LD1RA_0RC0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6159_02 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RE1LD_1LB0RB_0RD1LA_0LG0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1LE1RD_1RB0LB_0LD1RA_0RG0RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6159_03 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RF1LD_0LE0LC_1RA0RG_1RB1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6159_04 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RF1LD_0LE0LC_1RA1RG_1RB1RE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6159_05 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RF1LD_0LE1LG_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_1LF1RD_0RE1RG_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6159_06 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RG1LD_0LE0LC_1RA0RG_0RB1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6159_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RG1LD_0LE0LC_1RA0RG_0RB1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6159_08 : ~halts (TM_from_str "1RB0RF_0LC1RF_---0LD_1LE0RA_1LA0LB_1LC0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_---0RD_1RE0LA_1RA0RB_1RC0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_6159_09 : ~halts (TM_from_str "1RB0RF_0LC1RF_0RA0LD_1LE0RC_1RA0LB_0RG---_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6159_10 : ~halts (TM_from_str "1RB0RF_0LC1RF_0RF0LD_1LE---_1LF1LG_1RG0LA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LF_0LF0RD_1RE---_1RF1RG_1LG0RA_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6159_11 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_1LB1RA_0RD0LE_0RD0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6159_12 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_1LB1RA_0RD0LE_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6159_13 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_1LB1RA_0RD0LE_0RD0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6159_14 : ~halts (TM_from_str "1RB0RF_0LC1RF_1LE1LD_1LB1RA_0RD0LE_0RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
