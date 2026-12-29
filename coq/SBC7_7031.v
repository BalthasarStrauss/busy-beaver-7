(* SBC7_7031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7031_00 : ~halts (TM_from_str "1RB1LA_1LB1RC_1RE0RD_1LA1RC_1RF0LG_0LE---_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7031_01 : ~halts (TM_from_str "1RB1LA_1LC0LC_0LD1LC_1RE1RF_1RD---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7031_02 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RE0LD_1RC0LA_0LA1RF_0RG---_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7031_03 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RG0LD_1RE0LA_0RF---_0LA1RC_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7031_04 : ~halts (TM_from_str "1RB1LA_1LC0LC_0RG0LD_1RE1LF_0RF0LB_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_0LG0RD_1LE1RF_0LF0RB_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_7031_05 : ~halts (TM_from_str "1RB1LA_1LC0LC_1RF1RD_0LG1LE_1RC0RE_1LA---_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RC_1LF1LD_0RG1RE_1LC0LE_1RA---_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7031_06 : ~halts (TM_from_str "1RB1LA_1LC0LD_0LG1LD_1LE0RC_1RF1LF_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_0RG1RD_1RE0LC_1LF1RF_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7031_07 : ~halts (TM_from_str "1RB1LA_1LC0LD_0LG1LD_1LE0RE_1RF1LF_0LB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_0RG1RD_1RE0LE_1LF1RF_0RB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7031_08 : ~halts (TM_from_str "1RB1LA_1LC0LD_0RA0LB_1RF1LE_0RF0LG_0RC1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_0LA0RB_1LF1RE_0LF0RG_0LC1LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_7031_09 : ~halts (TM_from_str "1RB1LA_1LC0LD_0RA0LB_1RG1LE_1RE0LF_1LB0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_0LA0RB_1LG1RE_1LE0RF_1RB0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7031_10 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LA1LA_---0LE_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RA1RA_---0RE_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7031_11 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LA1LD_1LE0RE_1RF1LG_---0RA_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RA1RD_1RE0LE_1LF1RG_---0LA_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7031_12 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LA1LD_1LE0RG_1RF1LF_0LB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RA1RD_1RE0LG_1LF1RF_0RB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7031_13 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LD1LD_1LE0RE_1RF1LG_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RD1RD_1RE0LE_1LF1RG_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7031_14 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LD1LD_1LE0RE_1RF1LG_---0RA_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0RD_1RD1RD_1RE0LE_1LF1RG_---0LA_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
