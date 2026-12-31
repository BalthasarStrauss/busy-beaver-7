(* SBC7_11067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11067_00 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LF1RD_1LE---_0LC0LC_1LG1LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_0RF1LD_1RE---_0RC0RC_1RG1RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11067_01 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA0RD_0LE0RA_0LF1LE_1RG1LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_11067_02 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA0RD_1LB0LE_1LF---_0RD0LD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_11067_03 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA0RD_1LB0LE_1LF---_1LA0LD_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=1111 *)
Lemma sbc7_11067_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA1RD_1LE0RD_1RA0LF_1RB0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11067_05 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RD0LD_1LE1LD_1RF0LD_---0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11067_06 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RF0LD_0LA1LE_1RF0LD_1LB1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11067_07 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RF0LD_1RE1LD_0RA1LC_0RB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=- *)
Lemma sbc7_11067_08 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RG0RD_1LD0LE_0LF---_1LG1LD_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0] [1;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11067_09 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LA1RD_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11067_10 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LA1RD_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11067_11 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LE1LD_1RF0RA_1LF0LC_0LD1RD_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11067_12 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LE1RD_0LA---_1RF0LC_0LC0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11067_13 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LE1RD_0LA---_1RF0LC_0LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11067_14 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LE1RD_0LA---_1RF0LC_0LE0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
