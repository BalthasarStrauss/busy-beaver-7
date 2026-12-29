(* SBC7_3764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3764_00 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1LG_1LE0RE_1RC0LF_1LA0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3764_01 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RE_0LE0RG_1LA1RE_1LD---_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_02 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RE_1RE0RG_0LF---_1LA1RF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_03 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RE_1RE0RG_1LA---_1LA1RE_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_04 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RE_1RE0RG_1LA---_1LA1RF_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_05 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RF_1RE0RG_0LA---_1LA1LF_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_06 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RF_1RE0RG_0LC---_1LA1RE_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_07 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RF_1RE0RG_1LA---_1LA1RE_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_08 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RG_1LE0RE_0RB1RA_1LA1LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_3764_09 : ~halts (TM_from_str "1RB0LF_0LB0RC_1RD1RG_1LE0RF_1LC0LE_1LE1RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB0LC_1LD1LG_1RE0LF_1RC0RE_1RE1LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3764_10 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD0RD_1RE0LA_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3764_11 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD1LG_1RE0RD_1LF1RD_0RA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1RC_1RD1RG_1LE0LD_1RF1LD_0LA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3764_12 : ~halts (TM_from_str "1RB0LF_0LB1LC_1LD1RD_1RE0LA_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3764_13 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RF_0LF1RA_0RG1LE_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3764_14 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RG_0LA0RC_0RD0LC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
