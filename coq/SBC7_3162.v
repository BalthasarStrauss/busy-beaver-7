(* SBC7_3162.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3162) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3162_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RG0LD_0LE---_1LF1LB_0RB1LG_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LG0RD_0RE---_1RF1RB_0LB1RG_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3162_01 : ~halts (TM_from_str "1RB0LE_0LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3162_02 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE0RD_0RB0LF_1LF---_0LG0RA_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3162_03 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE0RD_1RC1RA_1LF0RA_1LA0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3162_04 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE0RD_1RC1RA_1LF0RA_1LA0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_3162_05 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE0RD_1RC1RA_1LF0RA_1LA1LC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_3162_06 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE0RD_1RC1RA_1LF0RA_1LA1LC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3162_07 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE1LD_1LB0RB_0LF---_1RG1LD_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LG_0LE1RD_1RB0LB_0RF---_1LG1RD_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3162_08 : ~halts (TM_from_str "1RB0LE_0LC1RG_0RE1LD_1LB0RB_0LF---_1RG1RB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LG_0LE1RD_1RB0LB_0RF---_1LG1LB_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3162_09 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0RD_1LE0RF_1RF0LA_0RB1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3162_10 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0RD_1RC1LB_1LF---_1LG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA0LD_1LC1RB_1RF---_1RG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3162_11 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA0RD_1RC1LB_1LF---_1RD0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA0LD_1LC1RB_1RF---_1LD0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_3162_12 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LF1LD_1RE---_0RB0LF_0RC1LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3162_13 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RA1RD_1RE0RB_1LF0RA_0LC1LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3162_14 : ~halts (TM_from_str "1RB0LE_0LC1RG_1RD0RC_1LA0RA_1LF---_0LG0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LG_1LD0LC_1RA0LA_1RF---_0RG0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
