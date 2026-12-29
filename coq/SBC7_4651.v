(* SBC7_4651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4651_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1RF_0LE0LE_1RA1LF_1LD1RD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4651_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1RF_1LE0LB_1LF0RF_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4651_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1RF_1LE1LE_1LF0RF_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4651_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1RF_1LE1LE_1LF1LB_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4651_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_1RD1RF_1LE1LE_1LF1RF_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_4651_05 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RE_0LE0RE_1LF0LC_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_4651_06 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RE_0LE0RE_1LG0LF_1LD---_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_4651_07 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RE_0LE0RE_1LG0LF_1LD---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100100 d1a=- *)
Lemma sbc7_4651_08 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RE_0LE1LB_1LF0LC_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4651_09 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RG_0LE0RA_1RA0LF_1LD1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4651_10 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RG_0LE0RB_1RA0LF_1LD0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4651_11 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RG_0LE0RB_1RA0LF_1LD1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_4651_12 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD0RG_0LE1RB_1RA0LF_1LD1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4651_13 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE---_0LF0RD_1RA0LG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_4651_14 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RD_0LF0LF_1RG1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.
