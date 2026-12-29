(* SBC7_4085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4085_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_0RB0LE_1RF---_1LA0LB_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4085_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_0RB0LE_1RF---_1LA0LF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4085_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_0RB1LE_0LF---_1LA0LF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_4085_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_1RC1RE_1LA0LA_0LE0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4085_04 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_1RC1RE_1LA0LA_0LE0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_4085_05 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_1RC1RE_1LA0LC_0LE0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4085_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB0RD_1RC1RE_1LA0LC_0LE0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_4085_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC0LD_1LE1LC_1RA1LA_---1RG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4085_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LA0RE_0RB0LD_1LA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4085_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LA0RE_0RB0LF_1LA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4085_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RC1RD_1LE0RE_0RB0LF_1LA1LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4085_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LC_1RE1LA_0RD1RF_1LC---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4085_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1RC_1LE---_---1LF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1LC_1RE---_---1RF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4085_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE0RD_0RB0LB_0RD1LA_1LA0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4085_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE1LD_0LB0RC_0RF0RE_0LA1RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
