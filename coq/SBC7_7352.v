(* SBC7_7352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7352_00 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD1RC_1LF1LA_---0LD_0LG0RF_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD1LC_1RF1RA_---0RD_0RG0LF_1LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7352_01 : ~halts (TM_from_str "1RB1LB_1RC1LF_0LC0RD_0RE---_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7352_02 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7352_03 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0LE_1LE1RC_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0RE_1RE1LC_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_7352_04 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0RB_0LE0LG_1LF0LC_0RA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7352_05 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD0LC_1RB1LE_0LG0LC_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RF_1RD0RC_1LB1RE_0RG0RC_---1LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7352_06 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD0LE_1RB1LE_0LG0LC_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RF_1RD0RE_1LB1RE_0RG0RC_---1LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7352_07 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD1RE_0RA1LD_1RF0RC_1RG0LB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7352_08 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD1RE_0RA1LD_1RF0RC_1RG0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_7352_09 : ~halts (TM_from_str "1RB1LB_1RC1LF_1RD0RC_1RE1RG_0LA---_1RB0LD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7352_10 : ~halts (TM_from_str "1RB1LB_1RC1LG_0LD0RE_1RE1LC_0RF0LB_1RA1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7352_11 : ~halts (TM_from_str "1RB1LB_1RC1LG_0RD0LE_1LE1RC_0LF0RB_1RC1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RG_0LD0RE_1RE1LC_0RF0LB_1LC1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7352_12 : ~halts (TM_from_str "1RB1LB_1RC1LG_0RD0LE_1LE1RC_0LF0RF_1RC1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RG_0LD0RE_1RE1LC_0RF0LF_1LC1RA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7352_13 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD0RE_0LE0LA_1RF0LC_0RC0RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_7352_14 : ~halts (TM_from_str "1RB1LB_1RC1LG_1RD1LC_1LC1RE_0RC1RF_0LG0RD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.
