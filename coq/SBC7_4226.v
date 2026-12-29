(* SBC7_4226.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4226) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4226_00 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1LF_1LE1RC_0RC1RG_0LB0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD1RF_1RE1LC_0LC1LG_0RB0RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4226_01 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1RG_1LE0RB_0LA1RC_1LE0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4226_02 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1RG_1LE0RB_0LA1RC_1LE0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_4226_03 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1RG_1LE0RB_0LA1RF_1LE0RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_4226_04 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB0RA_---0LE_0LC1LF_0RG0LB_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB0LA_---0RE_0RC1RF_0LG0RB_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_4226_05 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB0RF_0LA0LE_1RC0LG_0RD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB0LF_0RA0RE_1LC0RG_0LD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_4226_06 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD0RA_1LE0RD_0RF0LA_0LE0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD0LA_1RE0LD_0LF0RA_0RE0RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_4226_07 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD0RC_1LE0RA_0LA0LB_1LG---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_4226_08 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD0RC_1LE0RA_0LA0LB_1LG---_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4226_09 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1LE_0RE---_1LF0RF_0LC1RG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RD_1LD1RE_0LE---_1RF0LF_0RC1LG_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4226_10 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1RG_0LE0RA_1RA1LA_0RB1LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4226_11 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1RG_1LE0RB_0LD0LA_0LC0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4226_12 : ~halts (TM_from_str "1RB0LF_1RC1LD_1RD1RG_1LE0RB_0LD0LA_0LC1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4226_13 : ~halts (TM_from_str "1RB0LF_1RC1LE_0LC1RD_0RE0LA_1LF0RF_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0RC1LD_0LE0RA_1RF0LF_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_4226_14 : ~halts (TM_from_str "1RB0LF_1RC1LE_0LD0RG_1LA1LB_1RA0RD_0LD1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RE_0RD0LG_1RA1RB_1LA0LD_0RD1RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.
