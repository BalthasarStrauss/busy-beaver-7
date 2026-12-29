(* SBC7_7812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7812_00 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LD_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_7812_01 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF1LD_0RE0LC_---0LB_1RF0RA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_0RF1RD_0LE0RC_---0RB_1LF0LA_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_7812_02 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF1LD_1RE0LC_---0LA_1LA0RA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_0RF1RD_1LE0RC_---0RA_1RA0LA_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_7812_03 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF1LD_1RE0LC_---0LA_1RF0RA_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_0RF1RD_1LE0RC_---0RA_1LF0LA_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7812_04 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF1RD_0LB1RE_0RF0RB_1LA0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7812_05 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF1RD_0RC1RE_0RF0RB_1LA0RC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7812_06 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LF1RD_0RC1RE_0RF0RB_1LA0RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7812_07 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RC0RD_0RA1LE_0LF---_0LG0LA_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7812_08 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RC0RD_0RA1LE_0LF---_0LG1LB_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7812_09 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RC0RD_0RA1LE_0LF---_0LG1RF_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7812_10 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RF0LD_0LE0RE_1RC0LF_0RB0LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7812_11 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RF1RD_1LA0RE_0RB0LE_---0LD_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7812_12 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LA1LD_0LE0LF_1RF0LA_1RG---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_1RA1RD_0RE0RF_1LF0RA_1LG---_0LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7812_13 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LD0LB_1RE0RD_1RF1RD_0RA0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_7812_14 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LE0LD_1LE---_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_1RE0RD_1RE---_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.
