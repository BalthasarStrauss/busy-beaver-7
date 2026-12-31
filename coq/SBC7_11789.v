(* SBC7_11789.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11789) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11789_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RF0LD_1LE0RF_1LA0LB_1RG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_1LF0RD_1RE0LF_1RA0RB_1LG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11789_01 : ~halts (TM_from_str "1RB1RE_1LC1RE_---0LD_1LE1LF_1RB0RA_0LE0LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_---0RD_1RE1RF_1LB0LA_0RE0RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11789_02 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LA1LD_0LE0LC_1RF1RG_1RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11789_03 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LB1LD_0LE0LC_1RF1RG_1RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11789_04 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LD0LC_1LA1LF_0RB1RE_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LE_0RD0RC_1RA1RF_0LB1LE_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11789_05 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LF0LD_0LE1LA_1RF1LC_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11789_06 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LG0LD_1RA1LC_1RF---_0RG0RD_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11789_07 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LG0LD_1RA1LC_1RF---_0RG0RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11789_08 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LG0LD_1RA1LC_1RF---_1LG0RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11789_09 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_0LE1LA_1RF1LC_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11789_10 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_0LE1LA_1RF1LC_1RC1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11789_11 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RC1LD_0LE0LC_1RF1RG_1RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11789_12 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RD1LD_0LE0LC_1RF1RG_1RB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11789_13 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RG0LD_1RA0LG_1RF---_0RD0RD_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_11789_14 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RG0LD_1RA0LG_1RF---_0RD0RD_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
