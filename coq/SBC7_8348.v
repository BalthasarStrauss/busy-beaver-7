(* SBC7_8348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8348_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD---_0RE1LF_1LA0RC_0LG0RE_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD---_0LE1RF_1RA0LC_0RG0LE_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=25000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_8348_01 : ~halts (TM_from_str "1RB0LD_0RC0RF_0LD1RF_1LE0RA_1LA0LE_1LG0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_0RD1LF_1RE0LA_1RA0RE_1RG0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 25000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=1 d0=111001 d1=111101 d1a=1111 *)
Lemma sbc7_8348_02 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE1LB_0LA0LF_1RC---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE1RB_0RA0RF_1LC---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat G G F [0] [1] [0;1] [1] [1;1;1;0;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1;1;1] [0;1;0;0;1] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_8348_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB0RE_0LF---_1LG0LC_0RF0LG") c0.
Proof. solve_sbc7_vm 25000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_8348_04 : ~halts (TM_from_str "1RB0LE_0LC1RF_---0RD_0LE1LB_1RF1LD_0RG0RB_1LD1RA") c0.
Proof. solve_sbc7_vm 25000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8348_05 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE1LG_0RF---_1LC1RB_0RA0LG") c0.
Proof. solve_sbc7_vm 25000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_8348_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RA_0RA0LA_1RC0LF_0RC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8348_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LG_0LA0RC_1RF0LB_0LD1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00001000 d1=10001000 d1a=1 *)
Lemma sbc7_8348_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LA1LA_1RF0RB_0LF0RG_0RB0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1;1;0] (@nil Sym) [0;0;0;0;1;0;0;0] [1;0;0;0;1;0;0;0] [1;1;1;0;1;1;1;0] [1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=10 qR=00 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_8348_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_0LC1RE_1LF0LG_1RD0LD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0LA1RA_0RC1LE_1RF0RG_1LD0RD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [1;0] [0;0] [1;1;0] [0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8348_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LD_0RA0RF_1LC0LG_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 25000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8348_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LE0LD_1LC---_1LA0LD_1RG0LD_0RB0RG") c0.
Proof. solve_sbc7_vm 25000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8348_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LE1LD_1LC---_1LA0LD_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7_vm 25000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8348_13 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RA0LD_1RA1LF_0LD0RE_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_0LA0RD_1LA1RF_0RD0LE_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=11 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8348_14 : ~halts (TM_from_str "1RB0LE_1LC1LE_1RB0RD_---1LE_0LF0RE_1RC1LG_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_1LB0LD_---1RE_0RF0LE_1LC1RG_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.
