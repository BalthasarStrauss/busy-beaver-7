(* SBC7_11317.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11317) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11317_00 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LD0RD_1LE---_0RB1RF_1LG0LF_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_11317_01 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LD0RG_1LA1LE_1RA0RF_0LA0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11317_02 : ~halts (TM_from_str "1RB1RD_0RC1RE_1RD---_0LE0RF_1LF0LE_1RG1LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11317_03 : ~halts (TM_from_str "1RB1RD_0RC1RE_1RD0RD_1LE---_0RB1RF_1LG0LF_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_11317_04 : ~halts (TM_from_str "1RB1RD_0RC1RE_1RD1RA_0LD1LE_0LF0RG_0LA1LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LE_1LD1LA_0RD1RE_0RF0LG_0RA1RF_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_11317_05 : ~halts (TM_from_str "1RB1RD_0RC1RE_1RD1RA_0LD1LE_0LF0RG_0LA1LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LE_1LD1LA_0RD1RE_0RF0LG_0RA1RF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11317_06 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD---_1RE0RC_1LB0RA_1RA1LG_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11317_07 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD---_1RE0RG_1LB0RA_1RA1LG_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11317_08 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1LA1RE_1LC0RA_1RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11317_09 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE0RG_1LB0RA_1RA1LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11317_10 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE0RG_1LB0RA_1RA1LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11317_11 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE0RG_1LB0RA_1RA1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11317_12 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE0RG_1LC0RA_1RA1LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11317_13 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE0RG_1LC0RA_1RA1LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11317_14 : ~halts (TM_from_str "1RB1RD_0RC1RF_0LD0LF_1RE0RG_1LC0RA_1RA1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
