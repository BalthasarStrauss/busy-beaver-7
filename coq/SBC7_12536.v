(* SBC7_12536.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12536) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12536_00 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LB1RD_1RF0LE_---1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12536_01 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LC0LD_1LE0LB_1LF0RA_0RE0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RC0RD_1RE0RB_1RF0LA_0LE0RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12536_02 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LC0LD_1LE0LB_1LF0RA_1RE0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RC0RD_1RE0RB_1RF0LA_1LE0RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12536_03 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0LE_---0LE_1LF0LB_1LG0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0RE_---0RE_1RF0RB_1RG0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12536_04 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0LE_---0LE_1LF1LA_1LG0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0RE_---0RE_1RF1RA_1RG0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12536_05 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0LE_---1RB_1LF0LB_1LG0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0RE_---1LB_1RF0RB_1RG0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12536_06 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_12536_07 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_1LF0LE_---0LD_0LA0LB_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LA_1RF0RE_---0RD_0RA0RB_0RG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_12536_08 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_1RC0LE_1LD1LF_1LA---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12536_09 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_1RG0LE_---0LF_1LD1RC_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12536_10 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RA_1RG0LE_---0LF_1LD1RF_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_12536_11 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_---0LE_1LF0LB_1LG0RA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LE_---0RE_1RF0RB_1RG0LA_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12536_12 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_0RF1RE_---0LB_0RA0LG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12536_13 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_1LF1LC_---0LC_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12536_14 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_1RF1LC_---0LC_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
