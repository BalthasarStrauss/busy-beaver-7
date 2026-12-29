(* SBC7_4954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4954_00 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RG_0RF1LD_0LA1LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4954_01 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE0RG_1RF0LF_0RC1LD_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4954_02 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE1RD_1RF0LF_0RC1LG_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4954_03 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA1LG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4954_04 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RF_0LE1RG_1RB1LD_0RD1RB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4954_05 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RF_0RD1LE_0LF0RA_1RG0LG_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4954_06 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_0LE0RA_1RB0LF_0RC1LD_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4954_07 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_0LE0RA_1RB0LF_0RC1LD_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4954_08 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_0LE0RA_1RB0LF_0RC1LD_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4954_09 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_0LE1RF_0RF1LD_0LA0LE_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4954_10 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RG_0RE---_0RC1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4954_11 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LB_1LE1LF_1LG0LF_0LE0RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC---_1LD0RB_1RE1RF_1RG0RF_0RE0LF_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4954_12 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LC_0RE1LG_0LF1RA_0LG0LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4954_13 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LC_0RE1LG_0LF1RA_0LG0RE_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4954_14 : ~halts (TM_from_str "1RB0RB_0RC---_1RD0LC_0RE1LG_0LF1RA_1RE0LG_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.
