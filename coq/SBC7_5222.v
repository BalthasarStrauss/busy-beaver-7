(* SBC7_5222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5222_00 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_1RG1LF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5222_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RD0LC_1LE0RG_0LF---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5222_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RD0LC_1LE0RG_0LF---_1LA0LF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5222_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RF0LD_0LE---_1RC0LC_1LD0RB_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5222_04 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RF1LD_0LE0RB_1RC0LC_0LA1RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5222_05 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LB0LD_0LE1LC_1RF---_1LD1RF_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_1RB0RD_0RE1RC_1LF---_1RD1LF_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5222_06 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LD0LC_1RE1LC_---0RF_1RA1RB_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5222_07 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE1LD_0LC---_1LF0LD_1LB0RE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_1RE1RD_0RC---_1RF0RD_1RB0LE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_5222_08 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE1RD_1LE0LB_0LF0LD_1LG0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5222_09 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE1RD_1LE0LB_1LF0LD_0RD1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_5222_10 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE1RD_1LE0LB_1LF0LD_1LG1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5222_11 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE1RD_1LE0LB_1LF0LD_1RE1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5222_12 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LF1RD_1RE0LE_0RC1LF_0LD0RB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5222_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LF1RD_1RE0RG_0RC---_0LG1LC_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0LG_1RF1LD_1LE0LG_0LC---_0RG1RC_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_5222_14 : ~halts (TM_from_str "1RB0RC_1LA0RG_1RA1RD_1LE0LA_0LG0LF_0LD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
