(* SBC7_11954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11954_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC1LE_0RG0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11954_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_0LE1RA_1LC1LE_0RG0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11954_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1LE_0RG0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11954_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1LE_0RG0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11954_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1LE_0RG0RB_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11954_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1LE_0RG0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11954_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1RE_0RG0LB_1RB---") c0.
Proof. solve_sbc7b_vm 25000%N 4%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11954_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_0LF---_0LC0RB_1LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_11954_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0RE_0LE0LF_1RA0LF_1LD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11954_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0RG_1LE0LB_1RC0LF_0LD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_11954_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LD_1LE---_1LF1LB_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD1RD_1RE---_1RF1RB_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=111111 d1a=11111 *)
Lemma sbc7_11954_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LD_1LE---_1LF1LB_1RB0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD1RD_1RE---_1RF1RB_1LB0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11954_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LE_0LE1RA_0RF1LE_---0LG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_11954_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LE_1LE1RG_1LF0LD_1RA0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_11954_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1RE_0LE0LE_1RG1LF_0LD1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
