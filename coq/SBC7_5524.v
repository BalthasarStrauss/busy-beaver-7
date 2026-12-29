(* SBC7_5524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_00 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RA1LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_01 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RA1RE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_02 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_03 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_04 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD0LD_1RE0LF_1LF1LB_0RA0RE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5524_05 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD1LC_0RE1RA_1LF0RB_0LG---_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=011011 d1a=011 *)
Lemma sbc7_5524_06 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RD1RC_1LE---_0LB1LF_1RB0LD_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LD1LC_1RE---_0RB1RF_1LB0RD_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5524_07 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RE0LD_0RB1LF_1LA0LE_0LE---_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_08 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RE1LD_0LC0RE_0RF1LA_1LB1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_09 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RE1LD_0LC0RE_0RF1LA_1LB1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_10 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RE1LD_0LC0RE_0RF1LA_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5524_11 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RE1LD_1LB0LF_0RD1LA_0RC---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LE1RD_1RB0RF_0LD1RA_0LC---_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5524_12 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RE1LD_1LB1RE_1LF1LA_0LB1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LG_1LE1RD_1RB1LE_1RF1RA_0RB1LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5524_13 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RF0RD_0LE0RF_1LB1RC_0RE1LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5524_14 : ~halts (TM_from_str "1RB0RD_0LC0RG_1RF0RD_0LE0RF_1LB1RC_0RE1LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
