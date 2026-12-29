(* SBC7_3945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3945_00 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RD0RC_1LE0RC_1LA0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_1LD0LC_1RE0LC_1RA0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3945_01 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA0RC_1RD0RG_1LA0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3945_02 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA0RC_1RD0RG_1LA0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3945_03 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA0RC_1RD0RG_1LA0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3945_04 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0RD_1RC1RG_1LA0LF_1LE1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3945_05 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RG0LD_0LE0RC_1RF---_1LA0LA_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3945_06 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RG0LD_1LE0RC_0LF---_1LA0LA_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3945_07 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1LE_1LA1LG_0RF0RG_1RF0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1RE_1RA1RG_0LF0LG_1LF0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3945_08 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1LG_1LE0RE_0RA0LC_1RG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1RG_1RE0LE_0LA0RC_1LG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_3945_09 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RC_1LA0RE_---0RA_0LG1LE_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LC_1RA0LE_---0LA_0RG1RE_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_3945_10 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RC_1LA0RE_0RA0RA_0LD1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LC_1RA0LE_0LA0LA_0RD1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_3945_11 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RC_1LA0RE_0RA0RA_0LD1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LC_1RA0LE_0LA0LA_0RD1RG_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_3945_12 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RC_1LA0RE_0RA0RA_0LD1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LC_1RA0LE_0LA0LA_0RD1RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3945_13 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RE_1LA0RA_0LD0RC_1LD0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LE_1RA0LA_0RD0LC_1RD0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3945_14 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RE_1LA0RA_0LD0RC_1LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LE_1RA0LA_0RD0LC_1RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
