(* SBC7_8280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_8280_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LB0LG_1RB0RA_0RE0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8280_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_0LC1LD_0RB1LA_0RG0RC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_8280_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RE1LD_1RA0LB_1RB0RE_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_03 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LA0RD_0RB1LE_0LF---_1RD0LA_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_04 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LA0RD_0RB1LE_0LF---_1RD0LA_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_05 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_0LE0RF_1RF0LA_0RB---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_06 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_0LE0RF_1RF0LA_0RB---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_07 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LE0RA_1RE0RF_1RF0LF_0RB0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_08 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LF0RD_0RC0LE_0LC---_1RG1LB_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_0RF0LD_0LC0RE_0RC---_1LG1RB_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_09 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LF1RA_1RF0RE_0RB0LB_1RE0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8280_10 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LF1RA_1RF0RE_0RB0LC_1RE0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_8280_11 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8280_12 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LG0RA_0RE---_0RB0LF_1LC0RD_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_8280_13 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA0LD_1LE---_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA0RD_1RE---_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_8280_14 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA0LD_1LE---_1RF0LB_1LC0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_0LA0RD_1RE---_1LF0RB_1RC0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
