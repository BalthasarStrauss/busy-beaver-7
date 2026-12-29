(* SBC7_5822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5822_00 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1LB---_1LF1LB_1RG0LE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5822_01 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1LB---_1LF1LB_1RG1RE_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5822_02 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1LB0RD_1LF0RG_1RD0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5822_03 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1RE---_1LF1LB_1RG0LE_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_5822_04 : ~halts (TM_from_str "1RB0RE_0RC0LE_1RD1RA_1RE---_1LF1LB_1RG1RE_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5822_05 : ~halts (TM_from_str "1RB0RE_0RC0LF_0LD---_0RE0RA_1LF1RD_1RG1LF_1RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=010010 d1a=01 *)
Lemma sbc7_5822_06 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD0LC_1LE1RG_0LF---_0LG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_5822_07 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD1RF_1LE1RG_0LF---_0LG0RA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5822_08 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LC0LD_1RD1RA_1RA0RG_0LD1LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5822_09 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD---_0LE1RA_1RA0RD_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5822_10 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD---_1LA0RE_0RG0LC_0RD1RE_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5822_11 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD---_1LA0RE_0RG0LC_0RD1RE_1LD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5822_12 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD---_1LA0RF_0RD0LF_1RA1LG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5822_13 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0LG_0LE0LD_1RG0LF_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0RG_0RE0RD_1LG0RF_1LC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5822_14 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD0LG_0LE0LD_1RG0LF_1RC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD0RG_0RE0RD_1LG0RF_1LC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
