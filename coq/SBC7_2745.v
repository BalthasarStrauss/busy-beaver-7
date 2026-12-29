(* SBC7_2745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2745_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RE0LD_1LA0LD_1RF---_1RG0RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2745_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RF0LD_1LA1RC_1RA1RF_0RB1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2745_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RF0LD_1LA1RC_1RA1RG_0RB1LG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2745_03 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RG0LD_1LA0LD_1RF---_1RG0RB_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2745_04 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RG0RA_1LA1RC_1RF---_1LG0LD_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2745_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RG0RA_1LA1RC_1RF---_1LG0RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2745_06 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LC1LC_1RC0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_2745_07 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LE1LC_1RF1RE_0RG1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_2745_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1LE1LC_1RF1RE_1RG1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_2745_09 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0LD_1RE1LB_1RF1LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;1] [1;0;0;1;1;1] [0;1;1;0;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_2745_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0RA_0LC1LC_0RF1RE_0RG---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RA0LA_0RC1RC_0LF1LE_0LG---_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_2745_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0RA_0LC1LC_0RF1RE_0RG---_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RA0LA_0RC1RC_0LF1LE_0LG---_1RG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_2745_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LC0LD_1LE0RG_1RF1RE_0RD1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_2745_13 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LC0LD_1LE1LC_1RF1RE_0RG1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_2745_14 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LC0LD_1LE1LC_1RF1RE_1RG1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
