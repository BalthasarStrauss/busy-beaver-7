(* SBC7_7151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_00 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF0LD_1RE1LC_1LE1RF_---1RA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_01 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF0LD_1RE1LC_1LF---_---1RA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_02 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF0LD_1RE1LC_1RE1LF_---1RA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7151_03 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF1RD_1RF1RE_0RD---_1RG0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7151_04 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RA1LD_1RE0LB_0LD1RF_---1LA_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7151_05 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RA1LD_1RE0LB_1LD1RF_---1LA_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_06 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RA1RD_1RE0LE_1RF1LD_1RA---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_07 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RF1LD_1RE0LB_0LD1RF_---1LA_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_08 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RF1LD_1RE0LB_1LD1RF_---1LA_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7151_09 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LE1LD_0LC0RF_1LF1LF_0RA0LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RE1RD_0RC0LF_1RF1RF_0LA0RD_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7151_10 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LF1LD_0LE0LD_1LC0LE_0RA0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RF1RD_0RE0RD_1RC0RE_0LA0RG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7151_11 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LF1LD_0LE0LD_1LC0LE_0RA0RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1RF1RD_0RE0RD_1RC0RE_0LA0LB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_12 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RB0LD_0RD1LE_1LF0LD_1LA---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_13 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RB0LD_0RD1LE_1LF0LD_1RA---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7151_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RB0LD_0RE0LE_1LF1RB_1LA---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
