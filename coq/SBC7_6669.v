(* SBC7_6669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6669_00 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA1LD_0RB1RB_0LF1RD_0LD1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6669_01 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA1LD_0RB1RB_0LF1RD_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6669_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA1LD_0RB1RB_0LF1RD_1LC1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6669_03 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA1RD_0RB1LB_0LF1RD_1LC1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6669_04 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA1RD_0RB1LB_0LF1RD_1LC1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6669_05 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB1LF_0LC1RF_0RA---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB1RF_0RC1LF_0LA---_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6669_06 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB1LF_0LG1RF_0RA---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB1RF_0RG1LF_0LA---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6669_07 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0LD_1LB1RG_0LC1RF_0RA1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB0RD_1RB1LG_0RC1LF_0LA1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6669_08 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB0RD_---1LE_0LF1LE_1RF1RA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6669_09 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB1LD_1LE1RA_1LB1LF_1RA---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB1RD_1RE1LA_1RB1RF_1LA---_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6669_10 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB1LD_1LE1RA_1LB1LF_1RA---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB1RD_1RE1LA_1RB1RF_1LA---_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6669_11 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB1LD_1LE1RA_1LB1LF_1RC---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB1RD_1RE1LA_1RB1RF_1LC---_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6669_12 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RB1LD_1LE1RA_1LB1LF_1RC---_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_1LB1RD_1RE1LA_1RB1RF_1LC---_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6669_13 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_0RA1RC_1LF0LF_1RB1RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_6669_14 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_1RF1RA_0LA0RD_0RE0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.
