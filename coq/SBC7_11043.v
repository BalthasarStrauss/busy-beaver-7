(* SBC7_11043.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11043) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11043_00 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RA0RD_1RE0RA_0RB---_1RG1LF_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11043_01 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RA0RD_1RE0RA_1LF---_1RG1LF_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11043_02 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RE0RD_0LE---_0LF0RG_1RG1LE_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11043_03 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RE0RD_0LE---_0LF0RG_1RG1LE_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11043_04 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RE1RD_1RE---_0LF0RG_1RG1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11043_05 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RE1RD_1RE---_0LF0RG_1RG1LE_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_11043_06 : ~halts (TM_from_str "1RB1RC_1LA0LF_1RE0RD_0LC1RF_1LC0RG_1LB0LE_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11043_07 : ~halts (TM_from_str "1RB1RC_1LA0LF_1RG1LD_0LF0LE_0RA0RG_0LC1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11043_08 : ~halts (TM_from_str "1RB1RC_1LA0LF_1RG1LD_0LF0LE_0RA0RG_0LC1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11043_09 : ~halts (TM_from_str "1RB1RC_1LA0LF_1RG1LD_1LE0RE_0LC0RB_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RF_1LG1RD_1RE0LE_0RC0LB_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11043_10 : ~halts (TM_from_str "1RB1RC_1LA0LG_0LF1RD_0RE0LB_1LC0RC_1RD1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0RG_0RF1LD_0LE0RB_1RC0LC_1LD1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11043_11 : ~halts (TM_from_str "1RB1RC_1LA0LG_0RB0LD_1RA1LE_1LF0RE_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11043_12 : ~halts (TM_from_str "1RB1RC_1LA0LG_0RB0LD_1RA1LE_1LF1RG_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11043_13 : ~halts (TM_from_str "1RB1RC_1LA0LG_0RD1LC_0LG0RE_0RA0RF_0LB---_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11043_14 : ~halts (TM_from_str "1RB1RC_1LA0LG_0RD1LD_0LG0RE_0RA0RF_0LB---_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
