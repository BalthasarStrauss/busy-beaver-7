(* SBC7_12028.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12028) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12028_00 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_0LG0RA_0LB---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LG_0RG0LA_0RB---_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12028_01 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_0LG0RA_0LB---_0RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LG_0RG0LA_0RB---_0LG1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12028_02 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_0LG0RA_0LD---_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LG_0RG0LA_0RD---_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12028_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RG0RD_1RC1RE_0LA---_0RB1LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12028_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_---0LD_1RA1LE_1LA1LF_1RG1RC_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_12028_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_---0LD_1RA1LE_1LA1LF_1RG1RC_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_12028_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_---0LD_1RA1LE_1LA1LF_1RG1RC_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12028_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LA1RB_1LE0RC_1LA0RF_---0LG_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0RA1LB_1RE0LC_1RA0LF_---0RG_0RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12028_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LD0LC_1RE0LB_1LA---_1LD0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0RD0RC_1LE0RB_1RA---_1RD0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12028_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_0RD1LG_0RB---_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12028_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1LA0LG_0RB1RE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12028_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1LF0RF_0RB0LG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12028_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1LF0RF_0RB0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12028_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1LF0RF_0RB1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12028_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LE0LD_1RA0LB_1LF0RF_0RB1RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
