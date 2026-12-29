(* SBC7_7842.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7842) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7842_00 : ~halts (TM_from_str "1RB1LC_1RC1RC_1RD0RC_1LE0RG_0RF0LE_0LD1LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7842_01 : ~halts (TM_from_str "1RB1LC_1RC1RC_1RD0RC_1LE0RG_1LF0LE_1RC0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7842_02 : ~halts (TM_from_str "1RB1LC_1RC1RC_1RD0RC_1LE0RG_1RC0LF_1LE0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7842_03 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LA1LA_1RF1RE_0RD0RG_0RB0LA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7842_04 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LA1LA_1RF1RE_0RD1RG_0RB0LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7842_05 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LB0LG_0RE---_1RF1RA_1LA1RA_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7842_06 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LB0LG_0RE---_1RF1RA_1LE1RA_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_7842_07 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LB0LG_0RE---_1RF1RA_1LF1RA_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7842_08 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD---_0LE1RF_0LB1LE_0RG0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7842_09 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD---_0LE1RF_0LB1LE_0RG0RD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7842_10 : ~halts (TM_from_str "1RB1LC_1RC1RD_0RD---_1LD1RE_0RG0LF_0LB1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7842_11 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0RF_0LA0LE_---1LF_1LG1RB_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD0LF_0RA0RE_---1RF_1RG1LB_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7842_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_0RG0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7842_13 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_0RG0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7842_14 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LC0LD_1RA1LD_0RB0RF_0RG0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
