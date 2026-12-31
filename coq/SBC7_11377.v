(* SBC7_11377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_11377_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD0LD_0LE0LC_1LF0RG_1RA1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD0RD_0RE0RC_1RF0LG_1LA1LF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11377_01 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD1LB_1RB0LF_0LF1LF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_1RD1RB_1LB0RF_0RF1RF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_11377_02 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LD1LD_1RB0LB_0RG0RF_1RA---_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_11377_03 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LF0RA_0RE---_1LC0RB_0LG0LC_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LE_1RF0LA_0LE---_1RC0LB_0RG0RC_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11377_04 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA0LD_0LE1LC_1LA1RF_1RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11377_05 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA0LD_0RA0RG_0LF---_1RC1LF_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11377_06 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA0LD_1LB1LC_0RA1RF_0LC1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11377_07 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LB_0LE1RB_0RF0LG_1LF0RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0111 d1a=0111 *)
Lemma sbc7_11377_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RC0LD_1LA1LC_1RF---_0RG0RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11377_09 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RE0LD_0LE1LC_1LA1RF_1RG---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11377_10 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RE0LD_1LC0RF_0LF0RA_0LA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11377_11 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RE0LD_1LC0RF_1LF0RA_0LA0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11377_12 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RE0LD_1LC1RF_0LF0RA_0LA0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11377_13 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RE0LD_1LC1RF_1LF0RA_0LA0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11377_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_---0LD_1LE1RF_1LA0LG_0LF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_---0RD_1RE1LF_1RA0RG_0RF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
