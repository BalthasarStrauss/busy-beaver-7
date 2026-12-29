(* SBC7_5184.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5184) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_5184_00 : ~halts (TM_from_str "1RB0RC_0RC0RE_1RD1RC_1LE0RE_0RA0LF_1LD1LG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5184_01 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD0LE_1LA0LC_1LF---_1LG0RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_0RD0RE_1RA0RC_1RF---_1RG0LG_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5184_02 : ~halts (TM_from_str "1RB0RC_0RC0RF_0LD1RG_1LE---_0LA1LF_0RC1LE_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5184_03 : ~halts (TM_from_str "1RB0RC_0RC0RF_0RD1LC_1LE1RB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_0LD1RC_1RE1LB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5184_04 : ~halts (TM_from_str "1RB0RC_0RC0RF_0RD1RB_1LE1LB_0LF---_0LG0LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_0LD1LB_1RE1RB_0RF---_0RG0RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5184_05 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD---_1LE0RA_1RE0LF_0RD1LG_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5184_06 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LC1RD_1LE0RF_1RF0LD_0RA0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5184_07 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD---_1RE0LF_0LF0RA_1LD1RF_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5184_08 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD0RE_1RE1LC_0RF1LA_1LC1RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5184_09 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD1RF_1LE---_0LA1LB_0RB0RD_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5184_10 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD1RF_1LE---_0LA1LB_0RB0RD_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5184_11 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD1RF_1LE---_0LA1RF_0RB0RD_0LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5184_12 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD1RF_1LE---_0LA1RF_0RB0RD_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5184_13 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD1RF_1LE0RB_0LA0LF_0RD1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5184_14 : ~halts (TM_from_str "1RB0RC_0RC0RG_0LD1RF_1LE0RB_0LA0LF_0RD1RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
