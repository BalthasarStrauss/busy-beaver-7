(* SBC7_6814.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6814) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6814_00 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_0RE0LD_0LB0RF_1LE1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6814_01 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6814_02 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6814_03 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6814_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6814_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE1LC_1RE1RC_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6814_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB1RD_---1LE_1LC0LE_1LA1RC_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_6814_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RC1RD_0RA0LE_0LB1RF_1LD0RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6814_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_0LE0RA_1RA1LC_0LA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6814_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_0LE0RA_1RA1LC_0LA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6814_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_0LE0RA_1RA1LC_1LA0LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6814_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_0LE0RA_1RA1LC_1LA0LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6814_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_0LE0RA_1RA1LC_1LA0RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_6814_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_0LE1RA_0LB1LE_0RC0RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=1111 *)
Lemma sbc7_6814_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LD_0LE1RA_1LF0RC_1LB1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RD_0RE1LA_1RF0LC_1RB1RF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.
