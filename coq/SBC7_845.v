(* SBC7_845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_845_00 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1LA1RF_0RF0LG_0RB1RA_0LG1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_845_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1LA1RF_0RF0RC_0RB1RA_0LG1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_845_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1LA1RF_0RF0RG_0RB1RA_0LG1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_845_03 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1LE0LC_0RF0RE_0LA1RE_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RG0RD_1RE0RC_0LF0LE_0RA1LE_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_845_04 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1LE1LG_0RF1RC_1RB1RA_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_845_05 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA1LC_1RF0LD_0RB0RA_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_845_06 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA1LC_1RF0LD_0RB0RA_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_845_07 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA1LC_1RF0LD_0RB0RA_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_845_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LG0LD_1RA1LC_1RF1RC_0RB0RA_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_845_09 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_0RB0LC_0RF1RA_1RG0RD_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_845_10 : ~halts (TM_from_str "1RB---_1LC1RE_0LG1LD_1RE0RG_1RF1RE_0RG0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_845_11 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_0LE1LC_1RF1LG_0RG0LB_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_845_12 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1LE0RF_1LF0LG_0LC1RC_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA0RD_1RE0LF_1RF0RG_0RC1LC_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_845_13 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1LE1RG_1LF0LF_0LC0RD_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LA0RD_1RE1LG_1RF0RF_0RC0LD_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_845_14 : ~halts (TM_from_str "1RB---_1LC1RE_0RA0LD_1RA0LG_1LB1RF_0RD0RA_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.
