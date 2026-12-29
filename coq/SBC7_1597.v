(* SBC7_1597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1597_00 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE0RG_0RF1RE_1LC0RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1597_01 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE1RG_0RF1RE_1LC0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1597_02 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE1RG_0RF1RE_1LC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1597_03 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE1RG_0RF1RE_1LC0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1597_04 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LA1LD_1RE1RG_0RF1RE_1LG0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1597_05 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LD0LD_1RE0LA_1RF---_0RG0RC_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1597_06 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LD0LD_1RE0LA_1RF---_0RG1RE_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_1597_07 : ~halts (TM_from_str "1RB0LB_1LC0RB_1RC0LD_1LE0RF_0LC1LC_1RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_1597_08 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RF1RD_0RC0RE_1LC1RG_0LA1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_1597_09 : ~halts (TM_from_str "1RB0LB_1LC0RC_0RG0LD_1LE0LB_1RF1LF_---1RC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_1597_10 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LD1RD_1RG1LE_---0LF_1LB0LA_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1RD1LD_1LG1RE_---0RF_1RB0RA_1RF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1597_11 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE0RC_0LC1LB_0RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE0LC_0RC1RB_0LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1597_12 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE0RC_0LC1LG_0RB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE0LC_0RC1RG_0LB0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1597_13 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE0RC_0LC1LG_0RD0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE0LC_0RC1RG_0LD0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1597_14 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE0RG_0LC1LB_0RD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE0LG_0RC1RB_0LD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
