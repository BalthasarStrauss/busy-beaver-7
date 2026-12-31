(* SBC7_12054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_12054_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1LC0LD_1RF0RA_0RB---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_12054_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0RD_0LB1LC_1LF0LD_1RA---_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110011 d1=111111 d1a=1111 *)
Lemma sbc7_12054_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0RD_0LB1LC_1LF0LD_1RA---_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12054_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0RD_0RA0LB_1RD1LC_0RC---_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12054_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0RD_0RA0LB_1RD1LC_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12054_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0RD_0RA0LB_1RD1RB_0RC---_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12054_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0RD_0RA0LB_1RD1RB_0RC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_12054_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE---_0LB1LE_0RA1LD_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_12054_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE---_0LB1LE_0RA1LD_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_12054_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE0RE_0LB---_1RF0RC_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_12054_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE1LC_0LB---_1RF0RC_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12054_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RC1LD_1LE---_1RF0LB_1LF0RA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LC1RD_1RE---_1LF0RB_1RF0LA_0RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_12054_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE1LD_1LB0RA_1LF1RA_1RD0RE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_12054_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE1LD_1LB0RA_1LG1RA_---0RE_1RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_12054_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_0LE0RD_1LF---_1RA0RG_1RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.
