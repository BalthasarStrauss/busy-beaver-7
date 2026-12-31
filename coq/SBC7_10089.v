(* SBC7_10089.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10089) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10089_00 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD1RC_---1RE_1LA0LG_1LE0LA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD1LC_---1LE_1RA0RG_1RE0RA_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10089_01 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD1RC_---1RE_1LA0LG_1LE0LA_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD1LC_---1LE_1RA0RG_1RE0RA_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_10089_02 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RA_0RE1LE_1LF---_0LG0RF_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_0LD0LA_0LE1RE_1RF---_0RG0LF_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=111001 d1a=1 *)
Lemma sbc7_10089_03 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RB_1LE0RA_0LF---_0RG0LA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_10089_04 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RC_1LE0RA_0LF---_0RG0LA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_10089_05 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0RC_1LE0RG_0LF---_0RG0LA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_10089_06 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB---_1LE0RE_1LA0RG_0LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB---_1RE0LE_1RA0LG_0RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_10089_07 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB---_1LE0RE_1LA0RG_0LG0RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LD_1RB---_1RE0LE_1RA0LG_0RG0LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10089_08 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB---_1RB1RE_0LF0RG_1LA0LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10089_09 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB---_1RE0RD_1LA1RG_0LE0LE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10089_10 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB---_1RE0RD_1LA1RG_0LE0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10089_11 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB0RB_1LF1RE_0LA0RG_1RA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10089_12 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB0RB_1LF1RE_0LA1RG_0LE0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10089_13 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD---_1RE0RD_1LA1RG_0LE0LE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10089_14 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LD---_1RE0RD_1LA1RG_0LE0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
