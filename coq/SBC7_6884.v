(* SBC7_6884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_6884_00 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RA_1LB0RE_0LC0LF_1LE0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LA_1RB0LE_0RC0RF_1RE0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_6884_01 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RA_1RB0LE_0LC0LF_1LE1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0LA_1LB0RE_0RC0RF_1RE1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_6884_02 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0RF_0LF0LE_---1LA_1RA1LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6884_03 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD0LD_0RE0LG_1LF0RA_0LC---_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_6884_04 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD0LD_0RE0LG_1LF0RA_0LC---_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_6884_05 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD0LD_0RE0LG_1LF1RA_0LC---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6884_06 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD1LA_0RE---_0LF0RA_1LG1RB_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_6884_07 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD---_0LE1LD_1RF0LB_0RA0LA_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_6884_08 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD---_1LE1LD_1RF0LB_1LA0RA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_0RD---_1RE1RD_1LF0RB_1RA0LA_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6884_09 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD---_1LE1LD_1RF0LB_1RC0RA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LE_0RD---_1RE1RD_1LF0RB_1LC0LA_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_6884_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0LD_0LF1LB_0RG1LC_1RE1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_6884_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0LD_0LF1LB_0RG1RD_1RE1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6884_12 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RC_1RF1LE_1LC0LF_0RA---_0LF0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6884_13 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RC_1RF1LE_1LC0LF_0RA---_0LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6884_14 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RC_1RF1LE_1LC0LF_0RA---_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
