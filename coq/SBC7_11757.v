(* SBC7_11757.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11757) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_11757_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_1LE1LB_1RA---_0RE0LB_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_11757_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG0LD_1LE1LB_1RA---_0RE0LB_1LG1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11757_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_1RE1RA_---0LF_0RG1LC_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11757_03 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_1RE1RA_---0LF_0RG1LC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11757_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_1RE1RA_---1LB_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11757_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_---0LD_1LE0LF_1RA0LA_0LB1LG_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11757_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_---0LD_1LE0LF_1RA0LD_0LB1LE_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11757_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_---1RD_0LB1LE_1RA0LF_1LE0LD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_11757_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD0LD_1LE0LF_1RA---_0LB0RF_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11757_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD0LD_1LE0LF_1RA---_0LB1LC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_11757_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_0LB0RD_1RF---_1RA1RA_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11757_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_0RC---_0LF0LG_1LG1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_0LC---_0RF0RG_1RG1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11757_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_0RC---_0LF0RB_1LG1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_0LC---_0RF0LB_1RG1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11757_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_0RC---_0LF1RB_1LG1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_0LC---_0RF1LB_1RG1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0110 d1a=01 *)
Lemma sbc7_11757_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LE0LD_1LE---_1RF1LB_0RA0LE_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_0RE0RD_1RE---_1LF1RB_0LA0RE_0RF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
