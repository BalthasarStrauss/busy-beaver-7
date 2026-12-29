(* SBC7_2947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_2947_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RG_1LE0LG_1RF0RE_---1LC_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LG_1RE0RG_1LF0LE_---1RC_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2947_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA---_1RE0LB_0RF1LB_0LB1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2947_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA---_1RE0LB_0RF1LB_1RA1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2947_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA---_1RE0LB_0RF1LB_1RA1RD_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2947_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_0RC---_1LA0LG_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2947_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_0RC---_1LA1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2947_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_0RC---_1LA1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2947_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_0RC1RB_0LE1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2947_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_0RC1RC_0LE1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2947_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_0RC1RC_0LE1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2947_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_1LD0RC_1LA1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2947_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_0LF1RE_1LD0RC_1LA1RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_2947_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_1LE1RE_0RF0LD_0RD0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2947_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_1LE1RE_0RF0LD_1LA0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2947_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0LD_1LE1RE_0RF0LD_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
