(* SBC7_12543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12543_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_0LF0RE_0RA0LC_1RE1RC_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12543_01 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_1LD0LE_1LF0LB_1LG0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD---_1RD0RE_1RF0RB_1RG0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12543_02 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_1LD0LE_1LF1LA_1LG0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD---_1RD0RE_1RF1RA_1RG0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12543_03 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_1LF0RE_0RA0LC_1RG0RE_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_12543_04 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0RA_0LA0LE_1LC1LF_0LG---_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0LA_0RA0RE_1RC1RF_0RG---_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12543_05 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD1LC_---0LE_1LF1LA_1LG0RA_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD1RC_---0RE_1RF1RA_1RG0LA_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12543_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD---_0LE0RF_1RF1LD_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12543_07 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LE_1LE0RF_1LC0LE_1RA0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12543_08 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LE_1LE0RF_1LC0LE_1RA0RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12543_09 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_0RG0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12543_10 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12543_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12543_12 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12543_13 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12543_14 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
