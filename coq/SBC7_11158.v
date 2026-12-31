(* SBC7_11158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11158_00 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RF1RD_1RG1RE_1LF---_0LD0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11158_01 : ~halts (TM_from_str "1RB1RC_1LC1LF_0RG0LD_1LE1LC_1RF1LF_---1RA_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11158_02 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LA0LD_1RE0LA_1RB0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=01 *)
Lemma sbc7_11158_03 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LE0LD_0LE1RF_1RC1LB_0RG---_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RF_1RE0RD_0RE1LF_1LC1RB_0LG---_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11158_04 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD0LB_0RF0RE_1RA---_1LF1RG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_11158_05 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD0LB_0RF0RE_1RA---_1LF1RG_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11158_06 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RD1LC_0RE1RE_0RF0RD_0RG0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11158_07 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB0LC_1LF0RA_0RE---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB0RC_1RF0LA_0LE---_1LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11158_08 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB0RB_0RF0RA_1RE---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB0LB_0LF0LA_1LE---_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11158_09 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB0RF_1LF0RA_1LA---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB0LF_1RF0LA_1RA---_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_11158_10 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB1RF_1LF0RA_0RA---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB1LF_1RF0LA_0LA---_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_11158_11 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE0LD_1LB1RF_1LF0RE_0RA---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_0RE0RD_1RB1LF_1RF0LE_0LA---_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11158_12 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LE1RD_0RF0RB_0RA1LF_0LB0RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_11158_13 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LF0LD_1LE1RG_0LB---_0RA0LG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_1RF0RD_1RE1LG_0RB---_0LA0RG_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_11158_14 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LF0LD_1LE1RG_0LB---_0RA0RA_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1RG_1RF0RD_1RE1LG_0RB---_0LA0LA_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
