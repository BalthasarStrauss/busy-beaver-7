(* SBC7_1692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1692_00 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RC_0RB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1692_01 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RC_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1692_02 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RB_0LA1LD_1RF0RG_0RB0RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1692_03 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1RG_0LE1LD_1RF1RG_1RE---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1692_04 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LE_0LF0RE_0RG1LD_1RG0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1692_05 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0LE_0RG0LA_1LF0RF_1RD---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_1692_06 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RF_1RC1LE_0LA0RD_---1RG_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_1692_07 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RF_1RC1LE_0LA0RD_---1RG_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_1692_08 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RF_1RC1LE_0LA0RD_---1RG_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1692_09 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD0LE_0LC---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_1692_10 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD1LC_1LB0RG_1RA0LF_1LE0RD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_1692_11 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD1LC_1LB0RG_1RA0LF_1LE1RB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1692_12 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LC0LD_0RG0LE_1LA---_1LD0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0RC0RD_0LG0RE_1RA---_1RD0LF_1RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_1692_13 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0LF_1RF1LE_0LC0LA_0RG0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_1692_14 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0LF_1RF1LE_0LC0LA_0RG1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;0] [1;1;1;0;0;0] [0;0;1;0;0;1] [1] [0;0;0] 15000%N. Qed.
