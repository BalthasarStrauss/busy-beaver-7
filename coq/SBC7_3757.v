(* SBC7_3757.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3757) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3757_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LB_1LA0RF_1LD1RD_---0RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3757_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LB_1LA0RF_1LD1RD_---0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3757_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LF_1LA1LF_1LD0RA_1LG0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RF_1RA1RF_1RD0LA_1RG0RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_3757_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RA_1LA0RF_1LD1RD_---0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3757_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RD_0LE---_1LF0RF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_3757_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RG_1LA1LF_1LD0RA_1LG0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LG_1RA1RF_1RD0LA_1RG0RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3757_06 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RA_0RG1RE_1LA0LF_0LD1RD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3757_07 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RA_1RA1LD_---0RF_1LC0RB_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_3757_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RB_0LA0RE_0RF1LC_1LC1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3757_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LB_---1RE_1LA0LF_0RB1RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3757_10 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LD_0LF0RE_1LD0RA_0RA1LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3757_11 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD---_0RE0RC_1RF1RB_0LB1LG_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3757_12 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0LF_1RE0RA_1LC1RA_1LD1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3757_13 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RB_0LD1LA_1LF---_0LB1LF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100000 d1=101010 d1a=10101 *)
Lemma sbc7_3757_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD0RE_1LE0RD_0LF0RA_1LA0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD0LE_1RE0LD_0RF0LA_1RA0RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [1;0;0;0] 15000%N. Qed.
