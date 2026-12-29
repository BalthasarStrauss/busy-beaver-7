(* SBC7_5420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5420_00 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_0LB0LG_0RF1RE_1LD---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5420_01 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_0LB0LG_0RF1RE_1LG---_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5420_02 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_1LB0LG_1RC1LF_0LE1LC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5420_03 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_1LB0LG_1RC1LF_0LE1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5420_04 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_1LB0RB_1LF0LE_1RA0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5420_05 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_1LE0RB_1LF0LE_1RA0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5420_06 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD0LG_1RF0RE_0RD---_1LB0RG_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5420_07 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD0LG_1RF0RE_0RD---_1LB1RB_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5420_08 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD0LG_1RF0RE_0RD---_1LB1RB_1RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5420_09 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD0LG_1RF0RE_0RD---_1LB1RG_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_5420_10 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD0RB_1RF1LE_---1LA_1LG1LC_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_5420_11 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD1RA_1LA1LE_1LB1LF_0LG0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RF_0RD1LA_1RA1RE_1RB1RF_0RG0RD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_5420_12 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD1RA_1LA1LE_1LB1LF_0LG0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RF_0RD1LA_1RA1RE_1RB1RF_0RG0RD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_5420_13 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD1RA_1LA1LE_1LB1LF_1LG0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RF_0RD1LA_1RA1RE_1RB1RF_1RG0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110 d1=010 d1a=- *)
Lemma sbc7_5420_14 : ~halts (TM_from_str "1RB0RC_1RC0LF_0LD1RA_1LG1LE_1LB1LF_0LB0LD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RF_0RD1LA_1RG1RE_1RB1RF_0RB0RD_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
