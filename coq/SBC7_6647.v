(* SBC7_6647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6647_00 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LF0LD_0RE---_1LC0RF_1RA0LE_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB0LC_1RF0RD_0LE---_1RC0LF_1LA0RE_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6647_01 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LF1RD_0RE1LE_1LA0RG_0LD---_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6647_02 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6647_03 : ~halts (TM_from_str "1RB0RG_1LB0RC_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6647_04 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LD_1LE0RF_1LF0RF_1RA0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RD_1RE0LF_1RF0LF_1LA0RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6647_05 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LD_1LE0RF_1LF0RF_1RA0LC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RD_1RE0LF_1RF0LF_1LA0RC_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6647_06 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LD_1LE0RF_1LF1RF_1RA0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RD_1RE0LF_1RF1LF_1LA0RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_6647_07 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LD_1LE0RF_1LF1RF_1RA0LC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RD_1RE0LF_1RF1LF_1LA0RC_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6647_08 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LE_0RA1LB_0LF---_1RD1RF_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RE_0LA1RB_0RF---_1LD1LF_0LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_6647_09 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LE_0RA1LB_0LF---_1RD1RF_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RE_0LA1RB_0RF---_1LD1LF_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6647_10 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LE_1RA0RD_0LA1LF_0RD---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RE_1LA0LD_0RA1RF_0LD---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_6647_11 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LE_1RA0RD_0LA1LF_0RD---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RE_1LA0LD_0RA1RF_0LD---_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6647_12 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LG_1LE---_1LF0RF_1RA0LC_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RG_1RE---_1RF0LF_1LA0RC_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6647_13 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LG_1LE---_1LF0RF_1RA0LC_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RG_1RE---_1RF0LF_1LA0RC_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_6647_14 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LG_1LE---_1LF1RF_1RA0LC_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RG_1RE---_1RF1LF_1LA0RC_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.
