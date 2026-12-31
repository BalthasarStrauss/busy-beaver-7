(* SBC7_10320.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10320) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10320_00 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RB_0RE1LF_---1LF_0LA0LD_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD1LB_0LE1RF_---1RF_0RA0RD_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10320_01 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RE_0LE---_0RG0LF_1LG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10320_02 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1RE_0LE---_0RG0LF_1RG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10320_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10320_04 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0LE_0RE---_1LF1RA_0LA1RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10320_05 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0LE_0RE---_1LF1RA_0RA1RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_10320_06 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0RA_0LE0LA_0LF1LD_0RA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0LA_0RE0RA_0RF1RD_0LA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_10320_07 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0RA_0LE0LA_0LF1LD_1LB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0LA_0RE0RA_0RF1RD_1RB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_10320_08 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0RA_0LE0LA_0LF1LD_1RC0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0LA_0RE0RA_0RF1RD_1LC0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_10320_09 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0RA_0LE0LA_0LF1LD_1RF0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0LA_0RE0RA_0RF1RD_1LF0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_10320_10 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0RE_0LE0LA_0LF1LD_0RA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0LE_0RE0RA_0RF1RD_0LA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_10320_11 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD0RG_0LE0LA_0LF1LD_0RA0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD0LG_0RE0RA_0RF1RD_0LA0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10320_12 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD1LE_0LE---_1LF0LC_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10320_13 : ~halts (TM_from_str "1RB1LG_0RC1RE_0LD0LA_1RE---_1RF1RC_1LC0RB_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10320_14 : ~halts (TM_from_str "1RB1LG_0RC1RE_0LD0LA_1RE---_1RF1RC_1LG0RB_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
