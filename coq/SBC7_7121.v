(* SBC7_7121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7121_00 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE---_1LF0LG_0LB1LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE---_1RF0RG_0RB1RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7121_01 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE---_1LF0LG_0LB1RA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE---_1RF0RG_0RB1LA_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7121_02 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE---_1LF0LG_0LB1RB_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE---_1RF0RG_0RB1LB_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7121_03 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE---_1LF1LA_0LC0LE_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE---_1RF1RA_0RC0RE_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7121_04 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE---_1LF1LC_0LC0LE_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE---_1RF1RC_0RC0RE_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7121_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE---_1RE0LF_0LB1RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE---_1LE0RF_0RB1LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7121_06 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE---_1RF0LG_0LB1LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE---_1LF0RG_0RB1RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_7121_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_0LF1LB_0RB---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_0RF1RB_0LB---_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7121_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_1LF1LB_0LC---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_1RF1RB_0RC---_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_7121_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_1LF1LB_0LC---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_1RF1RB_0RC---_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_7121_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_1LF1LB_0RA---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_1RF1RB_0LA---_0RC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_7121_11 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_1LF1LB_0RA---_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_1RF1RB_0LA---_0RF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_7121_12 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_1LF1LB_0RA---_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_1RF1RB_0LA---_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_7121_13 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_1LF1LB_0RA---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_1RF1RB_0LA---_1LB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_7121_14 : ~halts (TM_from_str "1RB1LA_1LC0RG_0RA0LD_1LE1LB_1LF1LB_0RB---_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LG_0LA0RD_1RE1RB_1RF1RB_0LB---_0RG1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
