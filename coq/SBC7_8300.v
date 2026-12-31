(* SBC7_8300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8300_00 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_0LA0LA_0RG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8300_01 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_0LA0LA_1RE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8300_02 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_0LA0RD_0RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8300_03 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_0LA0RD_0RG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8300_04 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_0LA0RD_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8300_05 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_0LA0RD_1RE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_8300_06 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_1RD0LA_0RG0LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8300_07 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_1RD0LA_0RG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_8300_08 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1LA_0LE1RF_1RD0LA_1LD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8300_09 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1RE_1LE0RF_0LB---_1LG0RC_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8300_10 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA0LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8300_11 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA1LG_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8300_12 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA0LE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8300_13 : ~halts (TM_from_str "1RB1LD_1RC0LC_0RD1RE_1LE1RF_0LB0RG_1RA1LE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8300_14 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1LE_1LF1RE_0RD0RC_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RC_1RA1RE_1RF1LE_0LD0LC_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
