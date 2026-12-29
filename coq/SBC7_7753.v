(* SBC7_7753.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7753) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7753_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1RA---_1RG1RF_0RB1RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7753_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LF_1LB1LA_1RG0LC_---0RE_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RF_1RB1RA_1LG0RC_---0LE_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7753_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1RE_1LA0RC_0RC1RF_0RD0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_---0LB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_04 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_---0LB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_0LA0LB_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_0LA0LB_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_0LB0LC_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_08 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_0LB0LC_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_09 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_0RE0LB_1RF0RG_0RA0RE_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_10 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_0RG0LB_1RF0LC_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_11 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_1LA0LD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_1RB0LB_1RF0RG_0RD0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_13 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_1RB0LB_1RF1RG_0RD0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7753_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LC_1RF0LB_1RF0RG_0RA0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
