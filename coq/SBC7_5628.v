(* SBC7_5628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5628_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB0LD_1LA1LG_1RA0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5628_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB0LD_1LA1LG_1RA1LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5628_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB0LD_1LA1LG_1RA1RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB1LC_1LA0LB_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5628_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB1LC_1LA0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB1LC_1LA0LB_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB1LC_1LA0LG_1RA0LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5628_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_0RB1LG_1LA0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5628_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_1LB1LA_1LF---_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_0RE0LA_1RB1RA_1RF---_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5628_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RA_1LB1LG_1LF---_1LG0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_0RE0LA_1RB1RG_1RF---_1RG0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_---1LC_1LA0LB_1RG1RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_---1LC_1LA0LB_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB0LD_1LA0LB_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB0LD_1LA0LB_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5628_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB0LD_1LA0LB_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
