(* SBC7_4313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4313_00 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0RE0RG_1LD0RF_0LB---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4313_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_0RE0RG_1LD1RF_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4313_02 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_1LB1RF_0LC0LE_0RD1LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RA1RD_1RB1LF_0RC0RE_0LD1RA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4313_03 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1RD_0LB---_1LF0RD_0RE0RG_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4313_04 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1RD_0RE0RG_1LD0RF_0LB---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4313_05 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1RD_0RE0RG_1LD1RF_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_4313_06 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1RC_0RA0LE_0LF---_1LG0RD_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RD1LC_0LA0RE_0RF---_1RG0LD_0RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4313_07 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1RC_1RD0LB_0RF1RA_0RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4313_08 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LD1RC_1RD0LB_0RF1RA_0RA0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_4313_09 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LE1RD_0RB1RF_1RC1RD_1LA---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4313_10 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LE1RD_0RB1RF_1RC1RD_1LA---_1LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_4313_11 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LF1LD_1LA1LG_1RA0RB_---0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RF1RD_1RA1RG_1LA0LB_---0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_4313_12 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LF1LD_1LA1LG_1RA1LF_---0RB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1RF1RD_1RA1RG_1LA1RF_---0LB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4313_13 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB0RB_0RD0LF_0LA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB0LB_0LD0RF_0RA1LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4313_14 : ~halts (TM_from_str "1RB0LG_0LC1RE_1RE1LD_1LB0RB_0RF0LA_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LE_1LE1RD_1RB0LB_0LF0RA_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
