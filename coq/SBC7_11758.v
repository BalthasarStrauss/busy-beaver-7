(* SBC7_11758.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11758) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_11758_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_1LE---_1RF1LB_0RA0LE_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_1RE---_1LF1RB_0LA0RE_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11758_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1RD_---0RE_0RB0LE_1RG0LE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11758_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1RD_---0RE_0RB1RC_1RG0LE_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11758_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1RD_---0RE_0RB1RC_1RG0LE_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11758_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LF1RD_---0RE_0RB1RC_1RG0LE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11758_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_1LE0LF_1RA---_0LB0RF_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11758_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_1LE0LF_1RA---_0LB0RF_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11758_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_1LE0LF_1RA---_0LB0RF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11758_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_1LE0LF_1RA---_0LB1LC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11758_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_1LE0LF_1RA---_0LB1LC_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11758_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_1LE0LF_1RA---_1RC0RF_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11758_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LD_1RF---_1RG1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11758_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_0RA0RD_1RC1LF_0LE1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11758_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_1RA0RC_0RD0LF_1LA1LF_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11758_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RC1LD_1RA1LB_1RD0RF_0LE0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.
