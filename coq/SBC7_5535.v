(* SBC7_5535.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5535) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_00 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_01 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_02 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_03 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_04 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_05 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_06 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_0RF0RA_1RG0LG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_07 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_1RF0RA_0RG0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5535_08 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RD1RE_1RF0RA_1RG0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5535_09 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RE0RD_1LB---_0LF0RA_1LG0RC_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5535_10 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RE0RD_1LE---_0LF0RA_1LG0RC_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5535_11 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RE1LD_1LB0RE_1LF0LG_1RA---_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LE_0LE1RD_1RB0LE_1RF0RG_1LA---_0LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5535_12 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD0RB_1RB1LB_0RB1RF_0RC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5535_13 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0RF_1LG---_0RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5535_14 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA1RF_0LG---_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
