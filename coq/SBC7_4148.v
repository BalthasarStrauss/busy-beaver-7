(* SBC7_4148.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4148) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4148_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC1RD_1LE0RG_1LF1LA_1RB0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC1LD_1RE0LG_1RF1RA_1LB0RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4148_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC1RD_1LE1RG_1LF1LA_1RB0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC1LD_1RE1LG_1RF1RA_1LB0RE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4148_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC1RD_1LE1RG_1LF1LA_1RB0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC1LD_1RE1LG_1RF1RA_1LB0RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4148_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RD_1LE1LE_0RA1LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LD_1RE1RE_0LA1RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=101 *)
Lemma sbc7_4148_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RG_0RB1RE_1LA---_0LG0LE_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_4148_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RF_0LE1RE_1LA---_1LC1LG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4148_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RB_1LE1LG_0LA0RC_1LE0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4148_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1RE_---1LF_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1LE_---1RF_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4148_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1RE_---1LF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1LE_---1RF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4148_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LE1LA_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RE1RA_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4148_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LF---_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RF---_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4148_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LF---_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RF---_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4148_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LF0LA_1LA0LG_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RF0RA_1RA0RG_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4148_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LF0LF_1LA1LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RF0RF_1RA1RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4148_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE---_1LF0LF_1LA1LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE---_1RF0RF_1RA1RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
