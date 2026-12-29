(* SBC7_5031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5031_00 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0RE_1LA---_1LF1RG_1LB0LF_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0LE_1RA---_1RF1LG_1RB0RF_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5031_01 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0RE_1LA---_1LF1RG_1LB0LF_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0LE_1RA---_1RF1LG_1RB0RF_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5031_02 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0RE_1LA---_1LF1RG_1LB0LF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD0LE_1RA---_1RF1LG_1RB0RF_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5031_03 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD1RB_1LB0RF_1LB1LD_1RG0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_5031_04 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD1RB_1LB0RF_1LB1LD_1RG0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5031_05 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD---_1LE0RF_1RB0RC_1RE1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_5031_06 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD0RG_1LE1RB_0LB1RA_1LB1LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5031_07 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD1RB_0RE0RA_0LF0LD_1LG1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5031_08 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD1RB_0RE0RA_0LF0LF_1LG1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5031_09 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD1RB_0RE0RA_0LF1RG_1LG1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5031_10 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD1RB_0RE0RA_1LD0LF_1LG1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5031_11 : ~halts (TM_from_str "1RB0RB_1RC0LF_0RD1RB_1RE0RA_1LA1LA_1LG1LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5031_12 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RF_0RB0LE_1LB0RE_0LD1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LF_0LB0RE_1RB0LE_0RD1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5031_13 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD0RF_1LE---_0LA0RB_1LG1RE_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD0LF_1RE---_0RA0LB_1RG1LE_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5031_14 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD0RG_1LE0RB_1RA0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
