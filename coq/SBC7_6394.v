(* SBC7_6394.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6394) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6394_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB0LD_0LE0LD_1RF1LD_0RB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6394_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6394_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6394_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6394_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RB1RD_1RF1LE_0LD0LE_0RB---_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6394_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RD1RD_0RB1LE_0LG0RA_0RB---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6394_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RF0LD_0LE---_1RF1LC_0RB1LD_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=100101 d1a=- *)
Lemma sbc7_6394_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LC_0LE0RG_1RF0LB_1RA---_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6394_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1LC_1RE0LB_---0RA_1RE1LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1RC_1LE0RB_---0LA_1LE1RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6394_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_1RA0LE_0LC0RC_0RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000010 d1=001010 d1a=001 *)
Lemma sbc7_6394_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LB---_1RF0LG_1LF0RA_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;0;1;0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6394_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LE---_1RF0LB_0LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_1RE---_1LF0RB_0RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6394_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0RD_0RB1LE_0LF---_1RD0LG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_6394_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LF0LD_1LE1LE_0LB0LC_0RG---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RF0RD_1RE1RE_0RB0RC_0LG---_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6394_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0LE1LC_0RB1LC_0LC---_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
