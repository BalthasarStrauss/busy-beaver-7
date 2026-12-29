(* SBC7_6640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6640_00 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD---_1RE0RA_0LF0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6640_01 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1LF_0LE0RA_1LF0LE_1RG1LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6640_02 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RA_0LE---_1RF0LB_0LA1LF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6640_03 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_0RC1LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6640_04 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RE_0LE---_1RF0LB_1LA0LA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6640_05 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6640_06 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6640_07 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6640_08 : ~halts (TM_from_str "1RB0RG_0RC1RD_1RD---_1LE0RG_1RF0LE_1LA0RC_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_6640_09 : ~halts (TM_from_str "1RB0RG_0RC1RE_0LD0LB_1LE0LF_1RG1RD_---1LC_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6640_10 : ~halts (TM_from_str "1RB0RG_0RC1RE_0LD1LC_1RE1RA_1RF0LC_1LE1RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_6640_11 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LB1RD_1LE0RE_1RA0LF_0LE0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_6640_12 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0RA_1LE---_0LF0LB_1RB0LC_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD0LA_1RE---_0RF0RB_1LB0RC_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6640_13 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0RD_1LE1RA_0LF0LF_1RB1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6640_14 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0RF_1LE1RC_0LA0LA_0RB1RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
