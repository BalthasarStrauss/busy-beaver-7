(* SBC7_4121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_4121_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RE1RD_0RC0RB_0LA1LE_1LC0RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_4121_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RF0LD_0LE0RE_1RC0LA_0RB0LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_4121_02 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RF0LD_0LE0RE_1RC0LF_0RB0LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4121_03 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RF0LD_0LE1RC_1RF0LA_0RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4121_04 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LB1RD_0RB1RE_1LA---_1LG1LA_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4121_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD0LC_1LE0LB_1RA0RE_0RE0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4121_06 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD0LC_1LE1RA_1RA0RE_0RE0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4121_07 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LD0LC_1LE1RF_1RA0RE_0RE0LF_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4121_08 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LE0RD_0RB0LB_0RA0RD_1RD---_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=100111 d1a=1 *)
Lemma sbc7_4121_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RA1LD_0LE1LF_1LF0RA_1RE1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_1LA1RD_0RE1RF_1RF0LA_1LE1RC_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4121_10 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RB0LD_0LE0RD_1RF0LA_0RC0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4121_11 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RB0LD_0LE1RF_1RF0LA_0RC0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4121_12 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RB0RD_1RC1RE_1LA0LA_0LE0RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4121_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RB0RD_1RC1RE_1LA0LC_0LE0RC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4121_14 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD1RD_0RB1RE_1LA---_1LG1LA_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
