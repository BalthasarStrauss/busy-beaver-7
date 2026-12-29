(* SBC7_4244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_4244_00 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_0LE0RA_0LF---_1LG1RF_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4244_01 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_0LE0RA_1LF---_1LG0LC_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4244_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_0LE0RA_1RF---_1LG1LF_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4244_03 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_1LE0RA_0LA---_1LG0LF_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4244_04 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_1LE0RA_0LA---_1LG1RE_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4244_05 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_1LE0RA_0LA---_1LG1RG_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4244_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_1LE0RA_0LF---_1LG0LF_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4244_07 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RC_0LE0RB_1RF---_1LA1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_4244_08 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RC_0LE0RB_1RF0RG_1LA0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4244_09 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RD_0RE0RG_1LA1RB_---1LG_1LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4244_10 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LA0LC_0LA---_1RG1LG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4244_11 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LA0RB_1RD0LF_1LE0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_4244_12 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LA0RB_1RD0LF_1LE0LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_4244_13 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LA1LA_0LA---_1RG1LG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_4244_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LE_1LA1LD_1RD0LG_1LD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LE_0LD1RE_1RA1RD_1LD0RG_1RD1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.
