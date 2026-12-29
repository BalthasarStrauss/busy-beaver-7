(* SBC7_6222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6222_00 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LC_0LE---_0LF1LE_1RF1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6222_01 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LD_1LC1RE_0LF---_1RB1LF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6222_02 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LD_1LE---_0LF1LE_1RF1RB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6222_03 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LD_1LE---_0LF1LE_1RF1RB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6222_04 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LD_1LE---_0LF1LE_1RF1RB_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6222_05 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LE_0LC---_0LF1LE_1RF1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_6222_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1RB_0LE1RA_1RC0LF_1LD0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6222_07 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1LC_0RE1RG_1LF---_1RD0RG_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6222_08 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1RG_1LE0RC_1RA1RF_0RA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6222_09 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1RG_1LE0RD_1RF0LC_0LC0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6222_10 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1RG_1RE1LF_0RF1LA_1LC1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0RD1LG_1LE1RF_0LF1RA_1RC1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6222_11 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RA0LD_1LE1RG_1RA0LD_1RG---_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6222_12 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE0RE_0LF1LG_1RC0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE0LE_0RF1RG_1LC0RA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6222_13 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE0RG_0LF---_1RC0LA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE0LG_0RF---_1LC0RA_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6222_14 : ~halts (TM_from_str "1RB0RF_1LB0LC_0RD0LE_1LE0RG_0LF---_1RC0LA_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB0RC_0LD0RE_1RE0LG_0RF---_1LC0RA_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
