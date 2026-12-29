(* SBC7_6513.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6513) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_6513_00 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RF1LD_1RE1RA_0LA1LF_0RD0LG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6513_01 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_0LC1LE_0RF1RB_0LA1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6513_02 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_0LC1LE_0RF1RB_0LA1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6513_03 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_0LC1LE_0RF1RB_0LF1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6513_04 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_0LC1LE_0RF1RB_0LF1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_6513_05 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_0LC1LE_0RF1RB_0LG1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6513_06 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_0LE0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LB_1LE1RD_0RE0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6513_07 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6513_08 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_1LB1RA_1LF---_1RE1RA_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6513_09 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LD0LB_1LE---_1LF1LA_1RG1LF_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6513_10 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LF0RD_0LE0RE_1RC---_1RA0LB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6513_11 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LF0RD_0LE1RE_1RC---_1RA0LB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6513_12 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LF0RD_0LE1RE_1RC---_1RA0LB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6513_13 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LF0RD_1LE0LG_0LB---_1RA0LB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6513_14 : ~halts (TM_from_str "1RB0RG_0LC0RC_1LF0RD_1LE0RA_0LB---_1RA0LB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
