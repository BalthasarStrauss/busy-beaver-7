(* SBC7_1217.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1217) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1217_00 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LA1LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1217_01 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LB0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1217_02 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LB0LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1217_03 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LB0LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1217_04 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LB1LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1217_05 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LB1LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1217_06 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1LB1LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1217_07 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE0RG_1RF0RC_1RG1LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1217_08 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RC1RD_0RE1RG_1RF0RC_1LB1LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_1217_09 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RF1LD_0LE0LA_1LC0RC_1RA1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_1LF1RD_0RE0RA_1RC0LC_1LA1LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_1217_10 : ~halts (TM_from_str "1RB0LB_0LC1LB_0LA1RD_1RE0RF_1RC0LB_1RD0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1217_11 : ~halts (TM_from_str "1RB0LB_0LC1LB_0RE0LD_1LA1LD_0RF---_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RB_0LE0RD_1RA1RD_0LF---_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1217_12 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LA---_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1217_13 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE0LD_1LA1LD_0RF---_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RB_1LE0RD_1RA1RD_0LF---_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1217_14 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_0LC0RE_0RF0LA_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
