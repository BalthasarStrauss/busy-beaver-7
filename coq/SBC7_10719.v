(* SBC7_10719.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10719) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10719_00 : ~halts (TM_from_str "1RB1RB_1RC0RD_0LB1LA_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10719_01 : ~halts (TM_from_str "1RB1RB_1RC0RD_0LC1LA_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10719_02 : ~halts (TM_from_str "1RB1RB_1RC0RD_0RD0RG_1LE1RB_0LF0LF_1RA1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10719_03 : ~halts (TM_from_str "1RB1RB_1RC0RD_0RD0RG_1LE1RB_0LF0LF_1RF1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10719_04 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LA---_0RE1RB_1LE1LF_0LG0LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LD_1RA---_0LE1LB_1RE1RF_0RG0RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10719_05 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LA0RG_1LE1RB_0LF0LF_1RF1LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10719_06 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LC1RD_0RG1LE_1RG0LF_1LE1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10719_07 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LC1RD_0RG1LE_1RG0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10719_08 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0LF_0RG1LE_1RG0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10719_09 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC0LE_---0LF_1LG0LF_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10719_10 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC0LE_1RG0LF_1LE0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10719_11 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC1RE_---1LF_1LG0LF_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10719_12 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_0RC1RE_---1LF_1RG0LF_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_10719_13 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_1LE0LE_0RF0LC_1RA1RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10719_14 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RA_1RB0LE_0LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LD_1RD0LA_1LB0RE_0RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
