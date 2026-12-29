(* SBC7_1660.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1660) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1660_00 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LD0LC_0LE0RA_1LF0RG_1RD0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_1660_01 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LE0LD_0RE0RG_0LF0RA_1RA1LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1660_02 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA0RB_1RE1RG_1LF0LE_0LC1LF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1660_03 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RF0LD_1LE0RF_1LA0LB_1RG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LD_1LF0RD_1RE0LF_1RA0RB_1LG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1660_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_0RE0RF_0LF0RA_1LG0RD_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_1660_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1LE1LG_0RF0RA_1RB1RA_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1660_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1LE1LG_0RF0RA_1RB1RF_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1660_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF0LG_0LG0RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1660_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF0LG_1LG0RA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1660_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF1LF_0LG0RA_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1660_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF1LF_1LG0RA_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1660_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF1LF_1LG0RA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1660_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF1LF_1LG0RA_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_1660_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF1LG_1LG0RA_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_1660_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_1RA1LF_0RF1LG_1LG0RA_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.
