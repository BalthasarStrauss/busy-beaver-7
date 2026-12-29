(* SBC7_6578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_6578_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB0RD_0LF1LB_0RG1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_6578_01 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB0RD_1LF1LB_1RD1RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_6578_02 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB0RD_1LF1LB_1RD1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6578_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LE---_1RF1LE_1RC1LB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6578_04 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LE---_1RF1LE_1RC1LB_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6578_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RF_1LE0RA_1RA1LF_0LD0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LF_1RE0LA_1LA1RF_0RD0LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6578_06 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RG_1RE1LF_1LF---_0LA0RB_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6578_07 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LD---_1LD0LE_1RE1RA_0LE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_6578_08 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LD0RB_1RE0LA_0RF1LC_1LC1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6578_09 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LD1LC_1RE1RA_1RF0LC_1LE1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6578_10 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_0LF1RB_0LA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6578_11 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_6578_12 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1LF_1LE1RB_1LA0LA_0LE1LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD1RF_1RE1LB_1RA0RA_0RE1RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6578_13 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD---_0LE1RA_1RD1RA_0LG1LF_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6578_14 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD---_0LE1RA_1RG1RA_0LE1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
