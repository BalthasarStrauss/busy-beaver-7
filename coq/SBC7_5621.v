(* SBC7_5621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5621_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LB0LD_1RA0LF_1LB0RE_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RB0RD_1LA0RF_1RB0LE_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5621_01 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LB0LD_1RA0LF_1LB0RE_1LD1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RB0RD_1LA0RF_1RB0LE_1RD1RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_5621_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LE0LD_1RA0LE_1RD1LF_0RG0LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_5621_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LE1RA_1LC1RF_1RA0LF_1RG0LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_5621_04 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LF1LD_0LE0RD_1RF1LB_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RF1RD_0RE0LD_1LF1RB_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5621_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LF1RD_---1LB_1RC1LC_0LG0RA_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0RF1LD_---1RB_1LC1RC_0RG0LA_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5621_06 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA1LD_1RC1RE_0LC0LF_---1LG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA1RD_1LC1LE_0RC0RF_---1RG_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_5621_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RC0LD_1RA0LE_1RD1LF_0RG0LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5621_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF0RG_1RC1RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5621_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF0RG_1RC1RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5621_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF0RG_1RC1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5621_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF0RG_1RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5621_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF1RG_1RC1RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5621_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF0RG_1RA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5621_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF0RG_1RA0LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
