(* SBC7_10769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10769_00 : ~halts (TM_from_str "1RB1RC_0LA0LG_1RD1LD_0RE0RE_1LF1RC_1LB0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_1LD1RD_0LE0LE_1RF1LC_1RB0RF_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10769_01 : ~halts (TM_from_str "1RB1RC_0LA0LG_1RD1LE_0RE0LB_1LF0RF_0LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10769_02 : ~halts (TM_from_str "1RB1RC_0LA0LG_1RD1RB_1LE0RC_---0LF_1LB1LB_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_1LD1LB_1RE0LC_---0RF_1RB1RB_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10769_03 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD0LB_1RE0LD_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110011 d1a=11 *)
Lemma sbc7_10769_04 : ~halts (TM_from_str "1RB1RC_0LA0RA_0RD0LC_1LE0RG_0LF---_1RA1LF_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;0;1;1] [1;1;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10769_05 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD---_1LE0LC_1RF0LE_1RG0RB_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10769_06 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD---_1LE0LC_1RF1LE_0RA1RG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10769_07 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD---_1RE0LC_1RF1LE_0RA1RG_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10769_08 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD0LG_1RG1LE_0RF1LF_1RA0LC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10769_09 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD0RG_1RF0LE_1LD1LE_---1RA_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10769_10 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LB_0RE0LF_1LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10769_11 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LB_1RE0LF_0LD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10769_12 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LB_1RE0LF_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10769_13 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LE_1LC0RA_0LD0LF_1LE0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD0RE_1RC0LA_0RD0RF_1RE0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10769_14 : ~halts (TM_from_str "1RB1RC_0LA0RA_1RD0LE_1LC0RA_0LD0LF_1LE1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LA_1LD0RE_1RC0LA_0RD0RF_1RE1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
