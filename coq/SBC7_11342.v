(* SBC7_11342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11342_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA1LF_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11342_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA1LF_1RA0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11342_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA1LF_1RA1LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11342_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA1LF_1RA1LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11342_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RB_1RA1RF_0LG1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_11342_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC0RF_1RA1LC_1RG0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_11342_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC1RF_1RD1LG_---0RB_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_11342_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LE0LD_1LC1RF_1RD1LG_---0RB_1LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11342_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF0LD_1LE0RB_0LB0LG_1RD1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF0RD_1RE0LB_0RB0RG_1LD1RB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=000 d1a=0001 *)
Lemma sbc7_11342_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1LA_0RE0LF_0RF1RG_1LB0RD_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1] [0;0;0] [1;1;1] [0;0;0;1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11342_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1RD_0LB1LE_0LA0LC_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF1LD_0RB1RE_0RA0RC_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11342_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1RD_0LB1LE_0LB0LC_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF1LD_0RB1RE_0RB0RC_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11342_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1RD_0LB1LE_0LC0LC_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF1LD_0RB1RE_0RC0RC_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11342_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1RD_0LB1LE_0RE0LC_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF1LD_0RB1RE_0LE0RC_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11342_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LF1RD_0LB1LE_1RB0LC_1LA0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LA_1RF1LD_0RB1RE_1LB0RC_1RA0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
