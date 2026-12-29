(* SBC7_6932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6932_00 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1LB_1LE0RE_0RA0LF_0LD0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6932_01 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1LF_0RE1LC_0LF1RA_0LC0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_6932_02 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RA_0LE0LA_1LB1RF_1LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6932_03 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RA_0LE0LA_1RF1RF_1LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6932_04 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RA_1LB0LE_0RF0RF_1LG0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6932_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RA_1LE1RE_0LA0LF_0LB1LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_6932_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RD_1LB0LF_1RG0LD_---1LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [1;0;0;1;0;0] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6932_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RD_1LE0RE_0RA0LF_0LD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_6932_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD1RD_1LE0RE_0RA0LF_0LD0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_6932_09 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LC0RD_0RE0RG_1LE1LA_1RB0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6932_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD---_1RE1LD_0RB1LF_0RA0LD_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6932_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0LA_1RB0LE_1LC1LD_1LE1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_0RD0RA_1LB0RE_1RC1RD_1RE1LF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6932_12 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0LD_0LE1LD_1RA0LD_0RA1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_6932_13 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0LD_0LF0LE_---1LC_1RG0LG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_6932_14 : ~halts (TM_from_str "1RB0RG_1RC1RF_0LD0LD_0LF0LE_---1LC_1RG0LG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.
