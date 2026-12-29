(* SBC7_2310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2310_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RD1LC_0RB1LA_0RG1RF_0LA---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_2310_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LA0LG_1RF0RE_1LA0RC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_2310_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_1LA1RB_1RF0RG_1LA0RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2310_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE1LD_0LE1LD_1RA1RF_0RA0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=111 *)
Lemma sbc7_2310_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RF0LD_1LA1RB_0RA---_1RG0RF_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_2310_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RG0LD_1LA1RB_1RF---_1LA0RC_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2310_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RG0LD_1RA1LC_1RF---_0RD0RA_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_2310_07 : ~halts (TM_from_str "1RB0LC_1LC1RF_---0RD_0RB0LE_1RF1LG_1LE1RA_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_---0LD_0LB0RE_1LF1RG_1RE1LA_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2310_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_---1LD_0LE0LG_0RF1LD_1LA0RD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_---1RD_0RE0RG_0LF1RD_1RA0LD_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2310_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_---1LD_0LE0LG_0RF1LD_1LA0RF_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_---1RD_0RE0RG_0LF1RD_1RA0LF_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2310_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_---1LD_0LE0LG_0RF1RB_1LA0RF_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_---1RD_0RE0RG_0LF1LB_1RA0LF_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2310_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_0LE0RF_1LA0RD_0RG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_0RE0LF_1RA0LD_0LG---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2310_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_0LE0RF_1LA1LA_0RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_0RE0LF_1RA1RA_0LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2310_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_0LE0RF_1LA1LA_0RG---_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_0RE0LF_1RA1RA_0LG---_1LB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2310_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LA0LD_0LE0RF_1RD1LA_0RG---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RA0RD_0RE0LF_1LD1RA_0LG---_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.
