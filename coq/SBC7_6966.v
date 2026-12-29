(* SBC7_6966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6966_00 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0LF_1LE1LG_0LF0LD_0RG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0RF_1RE1RG_0RF0RD_0LG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6966_01 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RA_1LE1LG_0LF0LD_0RG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LA_1RE1RG_0RF0RD_0LG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6966_02 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RD_0LA0RB_0LF---_1LF0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LD_0RA0LB_0RF---_1RF0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6966_03 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RD_0LA0RB_0LF0LG_1LE---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LD_0RA0LB_0RF0RG_1RE---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6966_04 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RE_1LE1LG_0LF0LD_0RG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LE_1RE1RG_0RF0RD_0LG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6966_05 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RG_0LA0LF_0LC---_1LC0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LG_0RA0RF_0RC---_1RC0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_6966_06 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0RG_1LE1LG_0LF0LD_0RG0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0LG_1RE1RG_0RF0RD_0LG0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6966_07 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD0LD_1LC1RE_0LA---_1RB1LG_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6966_08 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD0LD_1RE1RG_0LF---_1RB1LC_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6966_09 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD0LF_0LE0RA_1LC1LE_0RD0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6966_10 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RG_1LE0RB_1LA0LD_1RB1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6966_11 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RG_1LE0RB_1RA0LD_1RB1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6966_12 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD---_0LE0LE_0LF0RC_1LG0RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD---_0RE0RE_0RF0LC_1RG0LE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6966_13 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD---_0LE0LE_0LF0RC_1LG0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD---_0RE0RE_0RF0LC_1RG0LG_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6966_14 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD---_0LE0LE_0LF0RC_1LG1LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LG_1RD---_0RE0RE_0RF0LC_1RG1RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
