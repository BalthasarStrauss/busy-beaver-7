(* SBC7_11137.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11137) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11137_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RG0LD_1RE0LE_0RF1RA_1LB0RE_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_11137_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0LG0LE_1LF---_1RC0LD_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0RG0RE_1RF---_1LC0RD_1RF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_11137_02 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0LG0LE_1LF---_1RC0LD_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0RG0RE_1RF---_1LC0RD_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11137_03 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1RC_1RE0LC_---0RA_0RE0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11137_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LE0LD_0LB1RG_1RF0LG_0RA0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB---_0RC0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB---_0RC1LG_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_07 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB---_0RG0LB_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB---_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB---_0RG1LF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB---_1LG0LB_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_11 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB---_1RG0LB_0LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_12 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_0RB0LB_0RC1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_13 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_1RD0RB_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11137_14 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LE1LB_1RE1RC_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
