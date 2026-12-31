(* SBC7_12332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12332_00 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LD_1LE1LF_1LB0RG_---0RA_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12332_01 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RF1LD_1LE---_1LB0RG_0RC1LG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12332_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RF1LD_1LE---_1LB0RG_1LE1LG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12332_03 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LB1RC_---1LE_1LF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12332_04 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LB1RC_---1LE_1RF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_12332_05 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LD0LD_0LE1LC_1RE1RF_1RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12332_06 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LE0LD_0RB0RG_1LF1LB_1RG---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_0RE0RD_0LB0LG_1RF1RB_1LG---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12332_07 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RB1LD_0LE0RE_1RF1LB_0LA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_0LB1RD_0RE0LE_1LF1RB_0RA---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12332_08 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RB1LD_0LE0RE_1RF1LB_0RA---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_0LB1RD_0RE0LE_1LF1RB_0LA---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12332_09 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RB1LD_0LE0RE_1RF1LB_1LA---_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_0LB1RD_0RE0LE_1LF1RB_1RA---_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12332_10 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LA1LD_1LE1RE_1LF1LF_0LB0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_1RA1RD_1RE1LE_1RF1RF_0RB0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12332_11 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LB1RC_---1LE_1LF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12332_12 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LB1RC_---1LE_1RF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12332_13 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LD0LD_0RA1LE_1LF---_1LC0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12332_14 : ~halts (TM_from_str "1RB1RG_1LC0LD_1LD1LD_1LE0RE_1RF1LG_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RD_1RD1RD_1RE0LE_1LF1RG_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
